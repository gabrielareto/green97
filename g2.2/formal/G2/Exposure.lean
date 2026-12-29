import G2.Tail
import G2.Markers
/- Connect the history space in the entropy calculation to an actual
   owner experiment. The pushforward is stated on individual histories.
   Neither a test probability nor a common sampling factor is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
namespace G2
variable {R I Ω J : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

open Marker

structure History (sol : List Ω) (w : Ω → R) (bit : Ω → I → R) (i : I) (a r : R) where
  O : Type
  T : Type
  J : Type
  dec : DecidableEq O
  ord : Ω → Stage O T a r
  slot : Ω → I → O
  inj : ∀ ω x y, x ≠ i → y ≠ i → bit ω x ≠ 0 → bit ω y ≠ 0 →
    slot ω x = slot ω y → x = y
  states : List J
  trace : Ω → T → J
  seen : J → I → R
  boolean : ∀ j x, seen j x = 0 ∨ seen j x = 1
  observation : ∀ ω h x, x ≠ i → seen (trace ω h) x =
    bit ω x * (ord ω).earlier h (some (slot ω x))
  dist : Bool → J → R
  nn : ∀ m j, 0 ≤ dist m j
  unit : ∀ m, addUp states (dist m) = 1
  support : ∀ j, 0 < dist true j → 0 < dist false j
  push : ∀ (m : Bool) (f : J → R),
    addUp states (fun j => dist m j * f j) =
    addUp sol (fun ω => w ω * word (bit ω) (Stage.gate m i) *
      addUp (ord ω).hist (fun h => (ord ω).mass h * (ord ω).status m h none *
         f (trace ω h))) /
    addUp sol (fun ω => w ω * word (bit ω) (Stage.gate m i) * (ord ω).prob m none)

variable {sol : List Ω} {w : Ω → R} {bit : Ω → I → R} {i : I} {a r : R}

namespace History

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem seenProd (h : History sol w bit i a r) (ω : Ω) (x : h.T)
    (D : List I) (hd : i ∉ D) :
    word (h.seen (h.trace ω x)) D =
    word (bit ω) D *
      word (fun z => (h.ord ω).earlier x (some z)) (D.map (h.slot ω)) := by
  induction D with
  | nil => simp only [word, List.map_nil]; grind
  | cons j D ih =>
    have hji : j ≠ i := by intro e; apply hd; simp [e]
    have sub : i ∉ D := fun he => hd (List.mem_cons_of_mem _ he)
    rw [word, ih sub, word, List.map_cons, word, h.observation ω x j hji]
    grind

variable [DecidableLE R]

def tested (h : History sol w bit i a r) (D : List I) (j : h.J) :=
  decide (1 ≤ word (h.seen j) D)

theorem agree (h : History sol w bit i a r) (D : List I)
    (hd : i ∉ D) (m : Bool) :
    event h.states (h.dist m) (h.tested D) =
      Stage.condEvent sol w bit h.ord h.slot i D m := by
  have eq : event h.states (h.dist m) (h.tested D) =
      addUp h.states (fun j => h.dist m j * word (h.seen j) D) := by
    unfold event tested
    apply sumEq
    intro j
    rcases word01 (h.boolean j) D with h0|h1
    · rw [h0]; simp only [decide_eq_true_eq]; split <;> grind
    · rw [h1]; simp only [decide_eq_true_eq]; split <;> grind
  rw [eq,h.push m (fun j => word (h.seen j) D)]
  unfold Stage.condEvent
  congr 1
  apply sumEq
  intro ω
  unfold Stage.raw
  rw [← sumScale, ← sumScale]
  apply sumEq
  intro x
  rw [h.seenProd ω x D hd]
  grind

theorem tests (h : History sol w bit i a r) {k : Nat} {B : R}
    (hn : addUp sol w = 1) (hv : 0 < joint sol w bit [i])
    (ha : 2 ≤ a) (hr : a ≤ 3*r) (hr' : r < a) (hk : 6 * num k ≤ a)
    (hB : 0 ≤ B) (hβ : 1 ≤ B * beta k) :
    Tests (joint sol w bit) i k B h.states (h.dist true) (h.dist false) := by
  letI : DecidableEq h.O := h.dec
  intro D nd len
  obtain ⟨floor,ep,eq⟩ :=
    owner_tests h.ord h.slot i D hn hv ha hr hr' hk (by omega) nd h.inj
  have hd := (List.nodup_cons.mp nd).1
  refine ⟨h.tested D, factor a r D.length, ?_, ?_, ?_, ?_⟩
  · have := beta_pos (R:=R) k; grind
  · exact le_trans hβ (mul_le_mul_of_nonneg_left floor hB)
  · rw [h.agree D hd true]; exact ep
  · rw [h.agree D hd false]; exact eq
end History

/-- Finite data needed from the previous lemma for one conditional law.
    Only the nonnegative costs of the relevant markers are retained. -/
def Ledger (log : R → R) (sol : List Ω) (w : Ω → R) (bit : Ω → I → R)
    (ref : I → R) (idx : List I) (k : Nat) (budget : R) : Prop :=
  ∃ (a ds : R) (stages : List Nat) (delta rows : Nat → R) (g : Nat → I → R),
    2 ≤ a ∧ 6 * num k ≤ a ∧ 0 ≤ ds ∧ a ≤ 6 * sizeR stages ∧
    ds + addUp stages delta ≤ budget ∧
    addUp idx (fun i => info log (joint sol w bit [i]) (ref i)) ≤ ds ∧
    ∀ j ∈ stages, 0 ≤ delta j ∧ a ≤ 3*rows j ∧ rows j < a ∧
      addUp idx (g j) ≤ a*delta j ∧
      ∀ i ∈ idx, 0 ≤ g j i ∧ (0 < joint sol w bit [i] →
        ∃ h : History sol w bit i a (rows j),
          joint sol w bit [i] * kl log h.states (h.dist true) (h.dist false) ≤ g j i)

variable [DecidableLE R]

def OnFamilies (log : R → R) (s : List Ω) (w : Ω → R) (bit : Ω → I → R)
    (ref : I → R) (idx : List I) (k : Nat) (D n h : R) : Prop :=
  ∀ E : Ω → Bool, let u := s.filter E
    let p := addUp u w
    0 < p → Ledger log u (norm w p) bit ref idx k (D*(n*h-log p))

theorem families {log : R → R} {ref : I → R} {idx : List I} {k : Nat}
    {B D n h : R} (hB : 1 ≤ B) (hβ : 1 ≤ B * beta k)
    (all : OnFamilies log sol w bit ref idx k D n h) :
    EveryFamily log sol w bit ref idx k B D n h := by
  intro E
  dsimp only
  intro hp
  obtain ⟨a,ds,stages,delta,rows,g,ha,hk,hs,sz,pay,fee,each⟩ := all E hp
  refine ⟨a,ds,stages,delta,by grind, hs,sz,pay,
    fun j hj => (each j hj).1, ?_⟩
  intro j hj
  obtain ⟨_,hr,hr',gc,ht⟩ := each j hj
  refine ⟨g j, ?_, ?_⟩
  · intro l hl
    refine ⟨(ht l hl).1, ?_⟩
    intro hv
    obtain ⟨f,pr⟩ := (ht l hl).2 hv
    exact ⟨f.J, f.states, f.dist true, f.dist false,
      f.nn true, f.nn false, f.support, f.unit true, f.unit false,pr,
      f.tests (norm_one hp rfl) hv ha hr hr' hk (by grind) hβ⟩
  · rw [sumPlus]
    grind
end G2
