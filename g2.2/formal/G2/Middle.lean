import G2.Cost
/- A middle stage can be selected separately for every conditioning event.
   The number of augmented objects a can be quadratic in n. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
namespace G2
variable {R I Ω J : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Lemma 7 applied on a middle third of the stages. Delta may be
    summed over only these stages since all entropy costs are nonnegative.
    Funded records the interpretation of those costs in terms of actual
    event tests. The Stage file supplies the common-factor calculation. -/
def Middle (log : R → R) (V : List I → R) (ref : I → R)
    (idx : List I) (k : Nat) (B budget : R) : Prop :=
  ∃ (a ds : R) (stages : List Nat) (delta : Nat → R),
    0 < a ∧ 0 ≤ ds ∧ a ≤ 6 * sizeR stages ∧
    ds + addUp stages delta ≤ budget ∧
    (∀ j ∈ stages, 0 ≤ delta j) ∧
    (∀ j ∈ stages, Funded log V ref idx k B (ds + a * delta j))

theorem minStage (s : List Nat) (d : Nat → R) (ne : s ≠ []) :
    ∃ j ∈ s, ∀ i ∈ s, d j ≤ d i := by
  induction s with
  | nil => contradiction
  | cons i l ih =>
    by_cases h : l = []
    · exact ⟨i, by simp, by simp [h]⟩
    obtain ⟨j,hj,hmin⟩ := ih h
    by_cases hh : d i ≤ d j
    · refine ⟨i, by simp, ?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with e | e
      · rw [e]; grind
      · exact le_trans hh (hmin t e)
    · refine ⟨j, by simp [hj], ?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with e | e
      · rw [e]; grind
      · exact hmin t e

theorem selectStage {log : R → R} {V : List I → R} {ref : I → R}
    {idx : List I} {k : Nat} {B budget : R} (st : Middle log V ref idx k B budget) :
    Funded log V ref idx k B (6*budget) := by
  obtain ⟨a,ds,s,d,ha,hs,hsize,hpay,hpos,hst⟩ := st
  have ne : s ≠ [] := by
    intro he
    rw [he] at hsize
    simp only [sizeR, addUp] at hsize; grind
  obtain ⟨j,hj,hmin⟩ := minStage s d ne
  obtain ⟨g,pg,target⟩ := hst j hj
  have low := monoOn s (f:=fun _ => d j) hmin
  rw [one_sum] at low
  have h := mul_le_mul_of_nonneg_right hsize (hpos j hj)
  unfold sizeR at h
  refine ⟨g,pg,le_trans target ?_⟩
  grind

/-- Raw observation, normalized only by n, on the given outcome. -/
def observe (n : R) (L : List (R × List I)) (b : I → R) :=
  raw L (word b) / n

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem meanRaw (L : List (R × List I)) (s : List Ω) (w : Ω → R)
    (bit : Ω → I → R) :
    addUp s (fun ω => w ω * raw L (word (bit ω))) = raw L (joint s w bit) := by
  unfold raw joint
  simp only [← sumScale]
  rw [swap s L (fun ω e => w ω * (e.1 * word (bit ω) e.2))]
  apply sumEq
  intro e
  apply sumEq
  intro ω
  grind

theorem clearDen (x : R) {y : R} (hy : 0 < y) : (x/y)*y = x := by
  have h := Field.mul_inv_cancel (show y ≠ 0 by grind)
  rw [Field.div_eq_mul_inv]
  calc
    _ = x*(y*y⁻¹) := by grind
    _ = x := by rw [h]; grind

def norm (w : Ω → R) (p : R) (ω : Ω) := w ω / p

theorem norm_one {s : List Ω} {w : Ω → R} {p : R} (hp : 0 < p) (e : addUp s w = p) :
    addUp s (norm w p) = 1 := by
  unfold norm
  simp only [Field.div_eq_mul_inv, sumScaleR, e]
  exact Field.mul_inv_cancel (by grind)

theorem norm_nn {w : Ω → R} {p : R} (hw : ∀ ω, 0 ≤ w ω) (hp : 0 < p) :
    ∀ ω, 0 ≤ norm w p ω := by
  intro ω
  apply (mul_le_mul_iff_of_pos_right hp).mp
  have := hw ω
  unfold norm
  rw [clearDen _ hp]
  grind

variable [DecidableLE R]
theorem cond_large {L : List (R × List I)} {n t : R} {ref : I → R}
    {s : List Ω} {w : Ω → R} {bit : Ω → I → R}
    (hn : 0 < n) (hw : ∀ ω, 0 ≤ w ω) (hone : addUp s w = 1)
    (dev : (∀ ω ∈ s, t ≤ observe n L (bit ω) - observe n L ref) ∨
           (∀ ω ∈ s, t ≤ observe n L ref - observe n L (bit ω))) :
    n*t ≤ mag (raw L (joint s w bit) - raw L (word ref)) := by
  let m := raw L (word ref)
  let f := fun ω => raw L (word (bit ω))
  rw [← meanRaw]
  have centers : observe n L ref * n = m := clearDen _ hn
  have obs (ω : Ω) : observe n L (bit ω) * n = f ω := clearDen _ hn
  have low (c : R) (h : ∀ ω ∈ s, c ≤ f ω) : c ≤ addUp s (fun ω => w ω * f ω) := by
    have hh := monoOn s (f:=fun ω => w ω * c) (g:=fun ω => w ω * f ω)
      (fun ω hω => mul_le_mul_of_nonneg_left (h ω hω) (hw ω))
    rw [sumScaleR, hone] at hh
    grind
  have high (c : R) (h : ∀ ω ∈ s, f ω ≤ c) : addUp s (fun ω => w ω * f ω) ≤ c := by
    have hh := monoOn s (f:=fun ω => w ω * f ω) (g:=fun ω => w ω * c)
      (fun ω hω => mul_le_mul_of_nonneg_left (h ω hω) (hw ω))
    rw [sumScaleR, hone] at hh
    grind
  change n*t ≤ mag (addUp s (fun ω => w ω * f ω) - m)
  rcases dev with h | h
  · have hh := low (m+n*t) (by
      intro ω hω
      have := mul_le_mul_of_nonneg_right (h ω hω) (show 0 ≤ n by grind)
      have := obs ω
      grind)
    unfold mag; grind
  · have hh := high (m-n*t) (by
      intro ω hω
      have := mul_le_mul_of_nonneg_right (h ω hω) (show 0 ≤ n by grind)
      have := obs ω
      grind)
    unfold mag; grind
end G2
