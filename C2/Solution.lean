module

public import Std

@[expose] public section

section
-- Dyadic.lean
/- Ordinary queens. The scalar contradiction and one finite slack identity are formalized.
   u(n) denotes log(Q_n / n!) and b(n) denotes log(T_n / n!).
   Values before eventual positivity may be arbitrary. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Std Lean.Grind Lean.Grind.OrderedRing
attribute [local instance] Semiring.natCast
namespace Dyadic
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def Eventually (p : Nat → Prop) : Prop := ∃ N, ∀ n : Nat, N ≤ n → p n

/-- Sublinear upper control. Multiplication avoids a division by the seed size. -/
def Upper (u b : Nat → R) : Prop :=
  ∀ c ε : R, 0 < c → 0 < ε →
    Eventually (fun n => c * (u n - b n) < ε * (n : R))

theorem natPos {n : Nat} (h : 0 < n) : (0 : R) < (n : R) := by
  cases n with
  | zero => omega
  | succ k =>
    rw [Semiring.natCast_succ]
    have := natCast_nonneg (R:=R) (a:=k)
    grind

/-- If the excess is eventually ≥ d and the cost of doubling the reference
    is at most e, the log doubling ratio exceeds any t < d - e infinitely often. -/
theorem obstruction {u b : Nat → R} {d e t : R}
    (ht : 0 ≤ t + e) (gap : t + e < d)
    (low : Eventually (fun n => d ≤ u n - b n))
    (cost : Eventually (fun n => b (2*n) - 2*b n ≤ e))
    (up : Upper u b) (N : Nat) :
    ∃ n : Nat, N ≤ n ∧ t < 2*u n - u (2*n) := by
  obtain ⟨i,hi⟩ := low
  obtain ⟨j,hj⟩ := cost
  let m := N + i + j + 1
  have pm : 0 < (m:R) := natPos (by unfold m; omega)
  apply Classical.byContradiction
  intro neg
  have step (n : Nat) (hn : m ≤ n) :
      2*(u n-b n-(t+e)) ≤ u (2*n)-b (2*n)-(t+e) := by
    have h1 := hj n (by unfold m at hn; omega)
    have h2 : 2*u n - u (2*n) ≤ t := by
      have hno : ¬ t < 2*u n - u (2*n) := fun hx => neg ⟨n,by unfold m at hn; omega,hx⟩
      grind
    grind
  have grow (k : Nat) :
      ∃ n : Nat, m ≤ n ∧ k ≤ n ∧
        (d-(t+e))*(n:R) ≤ (m:R)*(u n-b n-(t+e)) := by
    induction k with
    | zero =>
      have hh := hi m (by unfold m; omega)
      refine ⟨m,le_refl _,Nat.zero_le _,?_⟩
      have := mul_le_mul_of_nonneg_left hh (le_of_lt pm)
      grind
    | succ k ih =>
      obtain ⟨n,hn,kn,bound⟩ := ih
      have hh := mul_le_mul_of_nonneg_left (step n hn) (le_of_lt pm)
      refine ⟨2*n,by omega,by unfold m at hn; omega,?_⟩
      rw [Semiring.natCast_mul]
      grind
  obtain ⟨k,hk⟩ := up m (d-(t+e)) pm (by grind)
  obtain ⟨n,_,kn,bound⟩ := grow k
  have := hk n kn
  have := mul_nonneg (le_of_lt pm) ht
  grind

/-- Excludes even approximation by a sequence additive under doubling. -/
theorem noFit {u b : Nat → R} {d : R} (hd : 0 < d)
    (low : Eventually (fun n => d ≤ u n - b n))
    (cost : ∀ e : R, 0 < e → Eventually (fun n => b (2*n) - 2*b n ≤ e))
    (up : Upper u b) :
    ¬ ∃ a : Nat → R, (∀ n, a (2*n) = 2*a n) ∧
      ∀ ε : R, 0 < ε → Eventually (fun n => -ε ≤ u n-a n ∧ u n-a n ≤ ε) := by
  rintro ⟨a,ha,fit⟩
  let ε := d / 8
  have h8 : 8 * ε = d := by
    unfold ε
    rw [Field.div_eq_mul_inv]
    have hx := Field.mul_inv_cancel (show (8:R) ≠ 0 by grind)
    calc
      _ = d * (8 * (8:R)⁻¹) := by grind
      _ = d := by rw [hx]; grind
  have he : 0 < ε := by grind
  obtain ⟨k,hk⟩ := fit ε he
  obtain ⟨n,hn,hit⟩ := obstruction (t:=3*ε) (by grind) (by grind) low (cost ε he) up k
  have := hk n hn
  have := hk (2*n) (by omega)
  have := ha n
  grind

section Lift
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {K : Type} [Field K]

/-- Cell-mass increment multiplied by four, with preceding slack a
and an implicit right endpoint of 1. -/
def flux (a : K) : List K → K
  | [] => 0
  | b :: rest => (b⁻¹ - 1) * (a - 2*b + rest.headD 1) + flux b rest

/-- Sum of squared first differences weighted by the two reciprocals.
The final summand goes from the last slack to 1. -/
def energy (a : K) : List K → K
  | [] => (1-a)*(1-a)*a⁻¹
  | b :: rest => (b-a)*(b-a)*a⁻¹*b⁻¹ + energy b rest

theorem pairIdentity {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    (b-a)*(b-a)*a⁻¹*b⁻¹ = (a⁻¹-b⁻¹)*(b-a) := by
  have ha' := Field.mul_inv_cancel ha
  have hb' := Field.mul_inv_cancel hb
  calc
    _ = (b*a⁻¹*b⁻¹ - a*a⁻¹*b⁻¹)*(b-a) := by grind
    _ = (a⁻¹-b⁻¹)*(b-a) := by
      rw [show b*a⁻¹*b⁻¹ = a⁻¹*(b*b⁻¹) by grind, ha',hb']
      grind

theorem boundary (l : List K) (a : K) (ha : a ≠ 0) (hl : ∀ b ∈ l, b ≠ 0) :
    energy a l = flux a l + (a⁻¹-1)*(l.headD 1-a) := by
  induction l generalizing a with
  | nil =>
    have := Field.mul_inv_cancel ha
    simp only [energy,flux,List.headD_nil]
    calc
      _ = (a⁻¹-a*a⁻¹)*(1-a) := by grind
      _ = _ := by grind
  | cons b l ih =>
    have hb := hl b (by simp)
    have rest := ih b hb (fun c hc => hl c (by simp [hc]))
    simp only [energy,flux,List.headD_cons]
    rw [pairIdentity ha hb,rest]
    grind

theorem pairedSlacks (l : List K) (hl : ∀ b ∈ l, b ≠ 0) :
    flux 1 l = energy 1 l := by
  have one : (1:K) ≠ 0 := by grind
  have inv := Field.mul_inv_cancel one
  rw [boundary l 1 one hl]
  grind
end Lift
end Dyadic

end

section
-- Geometry.lean
/- C2. Exact finite lower bound from paired, truncated diagonal coordinates.
   For n = 2r+b with b ∈ {0,1}, index the r pairs of noncentral indices
   by j = 0,...,r-1 from the centre out. Their common h is r+b+j
   and their common 2|x| is 2j+b+1. The pair across both axes contributes
   3(2j+b+1)^2 / [6 Σ_{k=1}^h k²]. The odd central row contributes 0.
   The matrix projection inequality and this indexing interpretation are
   supplied by the paper. All scalar sums and bounds below are checked. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Std Lean.Grind Lean.Grind.OrderedRing
attribute [local instance] Semiring.natCast
namespace Geometry
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def sumTo (f : R → R) : Nat → R
  | 0 => 0
  | k+1 => sumTo f k + f k

def sixD (h : R) : R := h * (h+1) * (2*h+1)
def primitive (h : R) : R := h^2 * (h^2 - 1)
def gain (v b : R) (r : Nat) : R :=
  sumTo (fun j => 3 * (2*j+b+1)^2 / sixD (v+b+j)) r

theorem sixDSum (h : Nat) :
    sixD (h:R) = 6 * sumTo (fun j : R => (j+1)^2) h := by
  induction h with
  | zero => simp [sixD, sumTo, Semiring.natCast_zero]; grind
  | succ k ih =>
    rw [Semiring.natCast_succ, sumTo]
    unfold sixD at *
    grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem massSum (b : R) (r : Nat) :
    sumTo (fun j => 2*j+b+1) r = (r:R) * (r+b) := by
  induction r with
  | zero => simp [sumTo, Semiring.natCast_zero]; grind
  | succ k ih =>
    rw [Semiring.natCast_succ, sumTo, ih]
    grind

theorem costSum (a : R) (r : Nat) :
    2 * sumTo (fun j => sixD (a+j)) r = primitive (a+r) - primitive a := by
  induction r with
  | zero => simp [sumTo, Semiring.natCast_zero]; grind
  | succ k ih =>
    rw [Semiring.natCast_succ, sumTo]
    unfold sixD primitive at *
    grind

theorem massCost (r : Nat) (hr : 0 < r) (b : R) (hb : b=0 ∨ b=1) :
    2 * sumTo (fun j => sixD ((r:R)+b+j)) r ≤ 15 * ((r:R)*(r+b))^2 := by
  rw [costSum]
  unfold primitive
  have hr1 : 1 ≤ (r:R) := by
    cases r with
    | zero => omega
    | succ k =>
      rw [Semiring.natCast_succ]
      have := natCast_nonneg (R:=R) (a:=k)
      grind
  rcases hb with h | h <;> subst b
  · have := sq_nonneg (R:=R) (a:=(r:R))
    grind
  · have := mul_nonneg (mul_nonneg (show (0:R) ≤ r by grind)
               (show (0:R) ≤ r+1 by grind)) (show (0:R) ≤ r-1 by grind)
    grind

theorem squareBound (a w d : R) (hd : 0 < d) :
    60*a*w - 4*d ≤ 75*a^2*(3*w^2/d) := by
  rw [Field.div_eq_mul_inv]
  have hi := Field.mul_inv_cancel (show d ≠ 0 by grind)
  have he : d * (75*a^2*(3*w^2*d⁻¹)) = 225*a^2*w^2 := by
    calc
      _ = 225*a^2*w^2*(d*d⁻¹) := by grind
      _ = 225*a^2*w^2 := by rw [hi]; grind
  have hs := sq_nonneg (a:=15*a*w-2*d)
  apply Classical.byContradiction
  intro hn
  have ht := mul_lt_mul_of_pos_left
    (show 75*a^2*(3*w^2*d⁻¹) < 60*a*w - 4*d by grind) hd
  grind

theorem sumSquareBound (a v b : R) (hv : 0 < v+b) (r : Nat) :
    60*a*sumTo (fun j => 2*j+b+1) r - 4*sumTo (fun j => sixD (v+b+j)) r
    ≤ 75*a^2*gain v b r := by
  unfold gain
  induction r with
  | zero => simp [sumTo]; grind
  | succ k ih =>
    simp only [sumTo]
    have hk := natCast_nonneg (R:=R) (a:=k)
    have h : 0 < sixD (v+b+k) := by
      unfold sixD
      exact mul_pos (mul_pos (by grind) (by grind)) (by grind)
    have := squareBound a (2*(k:R)+b+1) _ h
    grind

theorem projection (r : Nat) (hr : 0 < r) (b : R) (hb : b=0 ∨ b=1) :
    2 ≤ 5 * gain (r:R) b r := by
  have hr0 : 0 < (r:R) := by
    cases r with
    | zero => omega
    | succ k =>
      rw [Semiring.natCast_succ]
      have := natCast_nonneg (R:=R) (a:=k)
      grind
  have hv : 0 < (r:R)+b := by grind
  let a := (r:R)*(r+b)
  have ha : 0 < a := mul_pos hr0 hv
  have hc : 2 * sumTo (fun j => sixD ((r:R)+b+j)) r ≤ 15*a^2 :=
    massCost r hr b hb
  have bound := sumSquareBound a _ _ hv r
  rw [massSum] at bound
  have hm : (r:R)*(r+b) = a := rfl
  rw [hm] at bound
  apply Classical.byContradiction
  intro hn
  have ht := mul_lt_mul_of_pos_left
    (show 5 * gain (r:R) b r < 2 by grind) (mul_pos ha ha)
  grind
end Geometry

end

section
-- Bridge.lean
/- Bridge to a ratio conjecture. This does not prove the count estimates.
   The paired local tests are credited to @Zihanbubu, Open Math Agents
   reduction oeis-a000170.R1.H2.R1 (24 Dec 2026), definitions H1 and H2.
   We did not import the upstream assertion or its placeholder. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Std Lean.Grind Lean.Grind.OrderedRing
attribute [local instance] Semiring.natCast
namespace Bridge
open Dyadic
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
def localOne (u : Nat → R) (n : Nat) : R := u (2*n+1) - u (n+1) - u n
def localTwo (u : Nat → R) (n : Nat) : R :=
  u (2*n+1) - u (2*n) - (u (n+1) - u n)

theorem splitObstruction {u b : Nat → R} {d e t : R}
    (ht : 0 ≤ t + e) (gap : t + e < d)
    (low : Eventually (fun n => d ≤ u n - b n))
    (cost : Eventually (fun n => b (2*n) - 2*b n ≤ e))
    (up : Upper u b) (N : Nat) :
    ∃ n : Nat, N ≤ n ∧ (2 * localOne u n < -t ∨ t < 2 * localTwo u n) := by
  obtain ⟨n,hn,h⟩ := obstruction ht gap low cost up N
  refine ⟨n,hn,?_⟩
  unfold localOne localTwo
  grind

/-- Two-sided epsilon convergence for sequences in an ordered field. -/
def tends (x : Nat → R) (v : R) : Prop :=
  ∀ ε : R, 0 < ε → Eventually (fun n => -ε ≤ x n - v ∧ x n - v ≤ ε)

/-- Q stands for the count cast to the field, f for factorial. Only eventual
positivity is required. The logarithm is supplied with its elementary laws. -/
theorem excludesEquivalent (Q f b : Nat → R) (log : R → R) {d : R}
    (hd : 0 < d)
    (pos : Eventually (fun n => 0 < Q n ∧ 0 < f n))
    (product : ∀ x y, 0 < x → 0 < y → log (x*y) = log x + log y)
    (quotient : ∀ x y, 0 < x → 0 < y → log (x/y) = log x - log y)
    (power : ∀ c : R, 0 < c → ∀ n : Nat, 0 < c^n)
    (atOne : ∀ x : Nat → R, tends x 1 → tends (fun n => log (x n)) 0)
    (low : Eventually (fun n => d ≤ log (Q n / f n) - b n))
    (cost : ∀ e : R, 0 < e → Eventually (fun n => b (2*n) - 2*b n ≤ e))
    (up : Upper (fun n => log (Q n / f n)) b) :
    ¬ ∃ c : R, 0 < c ∧ tends (fun n => Q n / (f n / c^n)) 1 := by
  rintro ⟨c,hc,hfit⟩
  apply noFit hd low cost up
  refine ⟨fun n => -log (c^n), ?_, ?_⟩
  · intro n
    dsimp only
    rw [show 2*n=n+n by omega, Semiring.pow_add,product _ _ (power c hc n) (power c hc n)]
    grind
  · intro ε hp
    obtain ⟨N,hn⟩ := (atOne _ hfit) ε hp
    obtain ⟨M,hm⟩ := pos
    refine ⟨N+M,?_⟩
    intro n h
    obtain ⟨hq,hf⟩ := hm n (by omega)
    have hc' := power c hc n
    have hf' : 0 < f n / c^n := by
      rw [Field.div_eq_mul_inv]
      apply mul_pos hf
      have hi := Field.mul_inv_cancel (show c^n ≠ 0 by grind)
      apply Classical.byContradiction
      intro nn
      have := mul_nonneg (le_of_lt hc') (show 0 ≤ -(c^n)⁻¹ by grind)
      grind
    have z := hn n (by omega)
    dsimp only at z ⊢
    rw [quotient _ _ hq hf',quotient _ _ hf hc'] at z
    rw [quotient _ _ hq hf]
    grind
end Bridge

end

section
-- Cloitre.lean
/- For the Left to Solve convention use integer differences before absolute
value. This lemma addresses the predicate, not the cardinality or limit. -/
set_option autoImplicit false
namespace C2
theorem absoluteTest {n : Nat} (σ : Fin n → Fin n) :
    (∀ i j : Fin n, i ≠ j →
      ((↑(σ i).val : Int) - (σ j).val).natAbs ≠ ((↑i.val : Int) - j.val).natAbs) ↔
    (Function.Injective (fun i => (↑(σ i).val : Int) - i.val) ∧
     Function.Injective (fun i => (↑(σ i).val : Int) + i.val)) := by
  constructor
  · intro h
    constructor <;> intro i j he <;> apply Classical.byContradiction <;>
      intro hn <;> have := h i j hn <;> dsimp only at he <;> omega
  · rintro ⟨hm,hp⟩ i j hn
    have d : (↑(σ i).val : Int) - i.val ≠ (↑(σ j).val : Int) - j.val :=
      fun h => hn (hm h)
    have s : (↑(σ i).val : Int) + i.val ≠ (↑(σ j).val : Int) + j.val :=
      fun h => hn (hp h)
    omega
end C2

/- A composite implication. The count, factorial and logarithm are parameters.
   ell = log 2, T = log(T_n/n!), q = log(Q_n/n!), f = log(F_n/n!).
   The determinant contribution on the right of gain is supplied by the
   matrix calculation. The finite scalar projection bound is discharged. -/
open Std Lean.Grind Lean.Grind.OrderedRing
attribute [local instance] Semiring.natCast
namespace C2
open Dyadic
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem composite (Q fac T f : Nat → R) (log : R → R) (ell : R)
    (logTwo : 2 ≤ 3*ell)
    (pos : Eventually (fun n => 0 < Q n ∧ 0 < fac n))
    (product : ∀ x y, 0 < x → 0 < y → log (x*y) = log x + log y)
    (quotient : ∀ x y, 0 < x → 0 < y → log (x/y) = log x - log y)
    (power : ∀ c : R, 0 < c → ∀ n : Nat, 0 < c^n)
    (atOne : ∀ x : Nat → R, Bridge.tends x 1 → Bridge.tends (fun n => log (x n)) 0)
    (gain : Eventually (fun n => ∃ r : Nat, ∃ b : R, 0 < r ∧ (b=0 ∨ b=1) ∧
      2*(f n - T n) ≥ ell - 1 + Geometry.gain (r:R) b r))
    (count : ∀ ε : R, 0 < ε → Eventually (fun n => f n - ε ≤ log (Q n / fac n)))
    (cost : ∀ e : R, 0 < e → Eventually (fun n => T (2*n) - 2*T n ≤ e))
    (up : Upper (fun n => log (Q n / fac n)) T) :
    ¬ ∃ c : R, 0 < c ∧ Bridge.tends (fun n => Q n / (fac n / c^n)) 1 := by
  let d : R := 1 / 60
  have hd : 60*d = 1 := by
    unfold d
    rw [Field.div_eq_mul_inv]
    have := Field.mul_inv_cancel (show (60:R) ≠ 0 by grind)
    grind
  have hp : 0 < d := by grind
  apply Bridge.excludesEquivalent Q fac T log hp pos product quotient power atOne _ cost up
  obtain ⟨i,hi⟩ := gain
  obtain ⟨j,hj⟩ := count d hp
  refine ⟨i+j,?_⟩
  intro n hn
  obtain ⟨r,b,hr,hb,lower⟩ := hi n (by omega)
  have := Geometry.projection r hr b hb
  have := hj n (by omega)
  grind
end C2

end

section
-- Deletion.lean
/- Ordinary queens. Exact collision and loss contractions for a finite
   list of live cells, before division by its total weight. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Std Lean.Grind
attribute [local instance] Semiring.natCast
namespace Deletion

abbrev Cell := Int × Int
inductive Side where
  | row | col | diff | add
  deriving DecidableEq
open Side
def coord (b : Cell) : Side → Int
  | row => b.1
  | col => b.2
  | diff => b.1 - b.2
  | add => b.1 + b.2

/-- Two label values in different families determine the cell.
    This also shows that distinct cells occupy disjoint ordered pairs. -/
theorem pairUnique {i j : Side} (hne : i ≠ j) {b e : Cell}
    (hi : coord b i = coord e i) (hj : coord b j = coord e j) : b = e := by
  cases i <;> cases j <;> first | exact (hne rfl).elim | (apply Prod.ext <;> simp only [coord] at * <;> omega)

inductive Contact where
  | miss | one (i : Side) | self
  deriving DecidableEq
def contact (b e : Cell) : Contact :=
  if b = e then .self
  else if coord b row = coord e row then .one row
  else if coord b col = coord e col then .one col
  else if coord b diff = coord e diff then .one diff
  else if coord b add = coord e add then .one add
  else .miss

def hit (k : Contact) (i : Side) : Bool :=
  match k with
  | .miss => false
  | .one j => decide (i = j)
  | .self => true

theorem hit_one_iff {b e : Cell} {j : Side} (hne : b ≠ e)
    (hj : coord b j = coord e j) (i : Side) :
    hit (.one j) i = true ↔ coord b i = coord e i := by
  simp [hit]
  constructor
  · intro he; subst i; exact hj
  · intro he; apply Classical.byContradiction; intro h; exact hne (pairUnique h he hj)

theorem hit_iff (b e : Cell) (i : Side) :
    hit (contact b e) i = true ↔ coord b i = coord e i := by
  unfold contact
  split
  · subst e; simp [hit]
  split
  · exact hit_one_iff (by assumption) (by assumption) i
  split
  · exact hit_one_iff (by assumption) (by assumption) i
  split
  · exact hit_one_iff (by assumption) (by assumption) i
  split
  · exact hit_one_iff (by assumption) (by assumption) i
  · cases i <;> simp_all [hit]

def sides : List Side := [row,col,diff,add]
def survivingPairs (k : Contact) : List (Side × Side) :=
  (sides.flatMap fun i => sides.map fun j => (i,j)).filter
    (fun ij => decide (ij.1 ≠ ij.2) && !hit k ij.1 && !hit k ij.2)

theorem six (i : Side) : (survivingPairs (.one i)).length = 6 := by
  cases i <;> rfl

variable {R : Type} [Field R]
def total {α : Type} (f : α → R) : List α → R
  | [] => 0
  | a :: xs => f a + total f xs

def lab (k : Contact) (v : R) (i : Side) : R := if hit k i then v else 0
def four (k : Contact) (v : R) : R :=
  lab k v row + lab k v col + lab k v diff + lab k v add
def same (k : Contact) (v : R) : R := if k = .self then v else 0
def lost (k : Contact) (v : R) : R := if k = .miss then 0 else v
def keepPairLoss (k : Contact) (v : R) (i j : Side) : R :=
  if hit k i || hit k j then 0 else lost k v
def lostNorm (k : Contact) (p : R) : R :=
  if k = .miss then 0 else total (fun _ => (-p)*(-p)) (survivingPairs k)

theorem preciseLoss (k : Contact) (v : R) :
    lost k v = four k v - 3 * same k v := by
  cases k with
  | one t => cases t <;> simp [lost, four, same, lab, hit] <;> grind
  | _ => simp [lost, four, same, lab, hit] <;> grind

theorem precisePair (k : Contact) (v : R) {i j : Side} (h : i ≠ j) :
    keepPairLoss k v i j = four k v - lab k v i - lab k v j - 2*same k v := by
  have hh := preciseLoss k v
  cases k with
  | miss => simp [keepPairLoss, lab, hit, same, lost, four] <;> grind
  | self => simp [keepPairLoss, lab, hit, same, four] <;> grind
  | one t =>
    simp [keepPairLoss, lab, hit, same, lost] at *
    grind

theorem totalConst {α : Type} (p : R) (xs : List α) (h : xs.length = 6) :
    total (fun _ => p) xs = 6*p := by
  have tall (ys : List α) : total (fun _ => p) ys = (ys.length : R)*p := by
    induction ys with
    | nil => simp only [total, List.length_nil, Semiring.natCast_zero]; grind
    | cons a xs ih =>
      simp only [total, ih, List.length_cons, Semiring.natCast_succ]
      grind
  rw [tall, h]; grind

theorem preciseSquare (k : Contact) (v p : R) :
    v * lostNorm k p = 6 * p*p * (four k v - 4*same k v) := by
  have hh := preciseLoss k v
  cases k with
  | miss => simp [lostNorm, same, lost] at *; grind
  | self =>
    rw [show lostNorm .self p = 0 from rfl]
    simp [same, lost] at *; grind
  | one t =>
    simp [lostNorm, same, lost] at *
    rw [totalConst _ _ (six t)]
    grind

/-- The proxy is q minus the loss on a surviving pair, with a special
    correction at the pivot itself. Here q is h - a and h counts hits. -/
theorem proxy (k : Contact) (a : R) {i j : Side} (hne : i ≠ j) :
    lab k (1:R) i + lab k (1:R) j - a =
      (four k 1 - a) - keepPairLoss k 1 i j - 2*same k 1 := by
  rw [precisePair k 1 hne]
  grind

/-- Linearised change divided by the original weight. Only a disjoint
    cell gets rebalanced; a destroyed pair contributes zero. -/
def linearChange (k : Contact) (q : R) (i j : Side) : R :=
  (if k = .miss then q else 0) - keepPairLoss k 1 i j

theorem proxyError (k : Contact) (a : R) {i j : Side} (hne : i ≠ j) :
    (lab k (1:R) i + lab k (1:R) j - a) - linearChange k (four k 1-a) i j =
      lost k (four k 1-a) - 2*same k 1 := by
  rw [proxy k a hne]
  unfold linearChange lost
  split <;> grind

def own (w : Cell → R) (b : Cell) (es : List Cell) : R :=
  total (fun e => same (contact b e) (w e)) es

theorem ownWeight (w : Cell → R) (b : Cell) (es : List Cell) (nd : es.Nodup) :
    own w b es = if b ∈ es then w b else 0 := by
  unfold own
  induction es with
  | nil => simp [total]
  | cons e xs ih =>
    obtain ⟨de, dx⟩ := List.nodup_cons.mp nd
    rw [total, ih dx]
    by_cases h : b = e
    · subst e; simp [same, contact, de]; grind
    · have hnot : contact b e ≠ .self := by
        unfold contact; split <;> grind
      simp [same, hnot, h]; grind

def load (w : Cell → R) (b : Cell) (i : Side) (es : List Cell) : R :=
  total (fun e => lab (contact b e) (w e) i) es

def U (w : Cell → R) (b : Cell) (es : List Cell) : R :=
  total (fun e => four (contact b e) (w e)) es

theorem fourLoads (w : Cell → R) (b : Cell) (es : List Cell) :
    U w b es = load w b row es + load w b col es + load w b diff es + load w b add es := by
  unfold U load
  induction es with
  | nil => simp only [total]; grind
  | cons e xs ih =>
    simp only [total, ih]
    unfold four
    grind

theorem massRemoved (w : Cell → R) (b : Cell) (es : List Cell)
    (nd : es.Nodup) (hb : b ∈ es) :
    total (fun e => lost (contact b e) (w e)) es = U w b es - 3*w b := by
  have aux (xs : List Cell) :
      total (fun e => lost (contact b e) (w e)) xs = U w b xs - 3*own w b xs := by
    unfold U own
    induction xs with
    | nil => simp only [total]; grind
    | cons e ys ih =>
      simp only [total, ih]
      rw [preciseLoss]; grind
  rw [aux, ownWeight w b es nd, ite_eq_left hb]

theorem pairMass (w : Cell → R) (b : Cell) (es : List Cell)
    (nd : es.Nodup) (hb : b ∈ es) {i j : Side} (hne : i ≠ j) :
    total (fun e => keepPairLoss (contact b e) (w e) i j) es =
      U w b es - load w b i es - load w b j es - 2*w b := by
  have aux (xs : List Cell) :
      total (fun e => keepPairLoss (contact b e) (w e) i j) xs =
        U w b xs - load w b i xs - load w b j xs - 2*own w b xs := by
    unfold U own load
    induction xs with
    | nil => simp only [total]; grind
    | cons e ys ih =>
      simp only [total, ih]
      rw [precisePair _ _ hne]; grind
  rw [aux, ownWeight w b es nd, ite_eq_left hb]

theorem squareCell (w : Cell → R) (b : Cell) (es : List Cell)
    (nd : es.Nodup) (hb : b ∈ es) :
    total (fun e => w e * lostNorm (contact b e) (w b)) es =
      6 * w b * w b * (U w b es - 4*w b) := by
  have aux (xs : List Cell) :
      total (fun e => w e * lostNorm (contact b e) (w b)) xs =
        6 * w b * w b * (U w b xs - 4*own w b xs) := by
    unfold U own
    induction xs with
    | nil => simp only [total]; grind
    | cons e ys ih =>
      simp only [total, ih]
      rw [preciseSquare]; grind
  rw [aux, ownWeight w b es nd, ite_eq_left hb]

theorem reciprocal (b e : Cell) : contact b e = contact e b := by
  simp only [contact, eq_comm (a := b) (b := e), eq_comm (a := coord b row) (b := coord e row),
    eq_comm (a := coord b col) (b := coord e col), eq_comm (a := coord b diff) (b := coord e diff),
    eq_comm (a := coord b add) (b := coord e add)]

def sq (w : Cell → R) (b : Cell) : R := w b * w b

/-- Only lost cells, only surviving ordered pairs, with zero padding.
    The separate surviving-weight perturbation is not counted here. -/
def lossTrace (w : Cell → R) (es : List Cell) (e : Cell) : R :=
  total (fun b => lostNorm (contact b e) (w b)) es

theorem normPoint (k : Contact) (p : R) :
    lostNorm k p = 6 * (four k (p*p) - 4*same k (p*p)) := by
  have hh := preciseSquare k 1 p
  cases k with
  | one t => cases t <;> simp [same, four, lab, hit] at * <;> grind
  | _ => simp [same, four, lab, hit] at * <;> grind

/-- For a fixed pivot e, exactly six times the sum over its four labels
    of the incident squared weights after excluding the pivot. -/
theorem squareAt (w : Cell → R) (e : Cell) (es : List Cell)
    (nd : es.Nodup) (he : e ∈ es) :
    lossTrace w es e = 6 * (U (sq w) e es - 4 * sq w e) := by
  have aux (xs : List Cell) :
      lossTrace w xs e = 6 * (U (sq w) e xs - 4 * own (sq w) e xs) := by
    unfold lossTrace U own sq
    induction xs with
    | nil => simp only [total]; grind
    | cons b ys ih =>
      simp only [total, ih]
      rw [normPoint (contact b e) (w b), reciprocal b e]
      grind
  rw [aux, ownWeight (sq w) e es nd, ite_eq_left he]

theorem pullCell (w : Cell → R) (b : Cell) (bs es : List Cell) :
    total (fun e => w e * lossTrace w (b::bs) e) es =
      total (fun e => w e * lostNorm (contact b e) (w b)) es +
      total (fun e => w e * lossTrace w bs e) es := by
  unfold lossTrace
  induction es with
  | nil => simp only [total]; grind
  | cons e xs ih =>
    simp only [total] at ih ⊢
    grind

/-- Exact weighted sum of the loss contribution, before division by
    total mass. This is 6Z minus 24 times the cubic mass. -/
theorem squareAverage (w : Cell → R) (es : List Cell) (nd : es.Nodup) :
    total (fun e => w e * lossTrace w es e) es =
      6 * total (fun b => sq w b * U w b es) es -
      24 * total (fun b => sq w b * w b) es := by
  have aux (bs : List Cell) (h : ∀ b ∈ bs, b ∈ es) :
      total (fun e => w e * lossTrace w bs e) es =
        6 * total (fun b => sq w b * U w b es) bs -
        24 * total (fun b => sq w b * w b) bs := by
    induction bs with
    | nil =>
      have hz (xs : List Cell) : total (fun e => w e * lossTrace w [] e) xs = 0 := by
        unfold lossTrace
        induction xs with
        | nil => rfl
        | cons e xs ih =>
          simp only [total] at ih ⊢
          grind
      rw [hz]; simp only [total]; grind
    | cons b xs ih =>
      have hb := h b (by simp)
      rw [pullCell, squareCell w b es nd hb, ih (fun c hc => h c (by simp [hc]))]
      simp only [total, sq]
      grind
  exact aux es (fun _ h => h)
end Deletion

end

section
-- Sums.lean
/- Finite sums and absolute values, from Green 97 G2.2 Base.lean, adapted from the earlier queens Matrix.lean. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
namespace C2
variable {R I J : Type} [Field R]
def addUp (s : List I) (f : I → R) : R := match s with
  | [] => 0
  | i :: t => f i + addUp t f

theorem sumEq (s : List I) {f g : I → R} (h : ∀ i, f i = g i) :
    addUp s f = addUp s g := by rw [funext h]

theorem sumPlus (s : List I) (f g : I → R) :
    addUp s (fun i => f i + g i) = addUp s f + addUp s g := by
  induction s with
  | nil => simp only [addUp]; grind
  | cons i t ih => simp only [addUp, ih]; grind

theorem sumMinus (s : List I) (f g : I → R) :
    addUp s (fun i => f i - g i) = addUp s f - addUp s g := by
  induction s with
  | nil => simp only [addUp]; grind
  | cons i t ih => simp only [addUp, ih]; grind

theorem sumScale (s : List I) (a : R) (f : I → R) :
    addUp s (fun i => a * f i) = a * addUp s f := by
  induction s with
  | nil => simp only [addUp]; grind
  | cons i t ih => simp only [addUp, ih]; grind

theorem sumScaleR (s : List I) (f : I → R) (a : R) :
    addUp s (fun i => f i * a) = addUp s f * a := by
  induction s with
  | nil => simp only [addUp]; grind
  | cons i t ih => simp only [addUp, ih]; grind

theorem swap (s : List I) (t : List J) (f : I → J → R) :
    addUp s (fun i => addUp t (f i)) = addUp t (fun j => addUp s (fun i => f i j)) := by
  induction s with
  | nil =>
    simp only [addUp]
    induction t with
    | nil => rfl
    | cons j u ih => simp only [addUp]; grind
  | cons i u ih => simp only [addUp, sumPlus, ih]

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem mono (s : List I) {f g : I → R} (h : ∀ i, f i ≤ g i) :
    addUp s f ≤ addUp s g := by
  induction s with
  | nil => simp only [addUp]; grind
  | cons i t ih => have := h i; simp only [addUp]; grind

end C2

end

section
-- Proxy.lean
/- C2. Pointwise and summed bounds for the three proxy substitutions.
   The scale r dominates p, the linear log increment |q|, the inverse
   off-diagonal sum |t|, and the relative first and second order errors
   as specified below. No asymptotic or analytic step is assumed checked. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Std Lean.Grind Lean.Grind.OrderedRing
namespace C2
variable {K I : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

def Between (x b : K) : Prop := -b ≤ x ∧ x ≤ b

theorem Between.mul {x a y b : K} (hx : Between x a) (hy : Between y b) :
    Between (x*y) (a*b) := by
  unfold Between at *
  have ha : 0 ≤ a := by grind
  have h₁ := mul_le_mul_of_nonneg_left hy.1 ha
  have h₂ := mul_le_mul_of_nonneg_left hy.2 ha
  by_cases y0 : 0 ≤ y
  · have := mul_le_mul_of_nonneg_right hx.1 y0
    have := mul_le_mul_of_nonneg_right hx.2 y0
    grind
  · have ny : 0 ≤ -y := by grind
    have := mul_le_mul_of_nonneg_right hx.1 ny
    have := mul_le_mul_of_nonneg_right hx.2 ny
    grind

theorem Between.sum (s : List I) (x b : I → K) (h : ∀ i, Between (x i) (b i)) :
    Between (addUp s x) (addUp s b) := by
  unfold Between at *
  induction s with
  | nil => simp only [addUp]; grind
  | cons i xs ih => have := h i; simp only [addUp]; grind

/-- u is the increment of a surviving cell and is set to zero on every
    deletion. l equals its weight on deletion and zero on survival. -/
theorem proxyResidual (p r u l q : K) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hq : Between q r)
    (cases0 : (l = 0 ∧ Between u (p*r) ∧ Between (u-p*q) (p*r*r)) ∨
              (l = p ∧ u = 0)) :
    Between u (p*r) ∧ Between (u-p*q) (p*r*r+l*r) := by
  rcases cases0 with a|a
  · obtain ⟨hl,hu,h⟩ := a
    rw [hl, Semiring.zero_mul, Semiring.add_zero]
    exact ⟨hu,h⟩
  · have h₁ := mul_nonneg hp hr
    have h₂ := mul_nonneg h₁ hr
    have h₃ := Between.mul (show Between p p by unfold Between; grind) hq
    obtain ⟨hl,hu⟩ := a
    subst l; subst u
    unfold Between at *
    grind

/-- The three local errors. v equals p on the pivot alone, zero elsewhere.
    The formulas follow by subtracting the proxy from the actual term. -/
def errLinear (p t u q v : K) := t*(u-p*q+2*v)
def errMass (p u q v : K) := 2*p*(u-p*q)+u*u+3*p*v
def errSquare (p u v : K) := 12*u*u-24*p*v

theorem proxyPoint (p r u l q t v : K)
    (hr : 0 ≤ r) (hp : 0 ≤ p ∧ p ≤ r) (hv : 0 ≤ v)
    (ht : Between t r) (hu : Between u (p*r))
    (herr : Between (u-p*q) (p*r*r+l*r)) :
    Between (errLinear p t u q v) (p*(r*r*r)+l*(r*r)+v*(2*r)) ∧
    Between (errMass p u q v) (p*(3*r*r*r)+l*(2*r*r)+v*(3*r)) ∧
    Between (errSquare p u v) (p*(12*r*r*r)+v*(24*r)) := by
  have hp0 : Between p r := by unfold Between; grind
  have hv0 : Between v v := by unfold Between; grind
  have hz : Between (u-p*q+2*v) (p*r*r+l*r+2*v) := by unfold Between at *; grind
  have hu' : Between u (r*r) := by
    have := mul_le_mul_of_nonneg_right hp.2 hr
    unfold Between at *
    grind
  have hl0 := ht.mul hz
  have hm0 := hp0.mul herr
  have hs0 := hu.mul hu'
  have hv1 := hp0.mul hv0
  unfold errLinear errMass errSquare Between at *
  grind

/-- Subtract proxy from actual. The block formulas follow from the three
    contact cases. t is the sum of off-diagonal entries of the inverse on
    that cell. z is its restriction to pairs of surviving labels. The
    weighted hit count p*h is l+3*v. -/
theorem proxySubtract (p u l q t v z : K) :
    (u*t-l*z) - (p*q*t-l*z-2*v*t) = errLinear p t u q v ∧
    (2*p*u+u*u-p*l) - (2*p*p*q-p*(l+3*v)) = errMass p u q v ∧
    (12*u*u+6*p*(l-v)) - 6*p*(l+3*v) = errSquare p u v := by
  unfold errLinear errMass errSquare
  grind

/-- Uniform finite bounds. Apply to a cell list for a fixed choice of
    pivot. l is the weight removed on each hit, v the weight on the pivot.
    Their total bounds are supplied separately, using the incidence counts.
    Only the survivor case needs a Taylor remainder estimate. -/
theorem proxyBounds (s : List I) (p u l q t v : I → K) (m r : K)
    (hr : 0 ≤ r) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ r) (hv : ∀ i, 0 ≤ v i)
    (ht : ∀ i, Between (t i) r) (hq : ∀ i, Between (q i) r)
    (hm : addUp s p = m) (hloss : addUp s l ≤ 4) (hpivot : addUp s v ≤ r)
    (cells : ∀ i, (l i = 0 ∧ Between (u i) (p i*r) ∧
                    Between (u i-p i*q i) (p i*r*r)) ∨
                  (l i = p i ∧ u i = 0)) :
    Between (addUp s (fun i => errLinear (p i) (t i) (u i) (q i) (v i)))
        (m*r*r*r+6*r*r) ∧
    Between (addUp s (fun i => errMass (p i) (u i) (q i) (v i)))
        (3*m*r*r*r+11*r*r) ∧
    Between (addUp s (fun i => errSquare (p i) (u i) (v i)))
        (12*m*r*r*r+24*r*r) := by
  have residual (i : I) := proxyResidual _ _ _ _ _ (hp i).1 hr (hq i) (cells i)
  have point (i : I) := proxyPoint _ _ _ _ _ _ _
    hr (hp i) (hv i) (ht i) (residual i).1 (residual i).2
  have h₁ := Between.sum s _ _ (fun i => (point i).1)
  have h₂ := Between.sum s _ _ (fun i => (point i).2.1)
  have h₃ := Between.sum s _ _ (fun i => (point i).2.2)
  simp only [sumPlus, sumScaleR, hm] at h₁ h₂ h₃
  have h₄ := mul_le_mul_of_nonneg_right hloss (mul_nonneg hr hr)
  have h₅ := mul_le_mul_of_nonneg_right hpivot hr
  unfold Between at *
  grind

end C2

end

section
-- Trace.lean
/- Dimension-free bounds for the two terms in the quadratic trace error.
   mA is a nonnegative entrywise majorant of A (one may take |A|). -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Std Lean.Grind Lean.Grind.OrderedRing
namespace C2
variable {K I : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

theorem Between.enlarge {x a b : K} (h : Between x a) (h' : a ≤ b) :
    Between x b := by unfold Between at *; grind

def doubleSum (s : List I) (f : I → I → K) :=
  addUp s (fun i => addUp s (f i))

theorem sumProduct (s : List I) (A B M : I → I → K) (w : K)
    (a : ∀ i j, Between (A i j) (M i j)) (b : ∀ i j, Between (B i j) w) :
    Between (doubleSum s (fun i j => A i j * B i j)) (doubleSum s M * w) := by
  unfold doubleSum
  rw [← sumScaleR]
  apply Between.sum
  intro i
  rw [← sumScaleR]
  apply Between.sum
  intro j
  exact (a i j).mul (b i j)

def oneTrace (s : List I) (A W : I → I → K) :=
  doubleSum s (fun i j => A i j * addUp s (fun k => A j k * W k i))
def twoTrace (s : List I) (A W : I → I → K) :=
  doubleSum s (fun i j => A i j *
    doubleSum s (fun k l => A k l * (W j k * W l i)))

theorem quadraticTrace (s : List I) (A W M : I → I → K) (w l L : K)
    (hw : 0 ≤ w) (a : ∀ i j, Between (A i j) (M i j))
    (b : ∀ i j, Between (W i j) w)
    (tot : doubleSum s M = L) (row : ∀ j, addUp s (M j) ≤ l) :
    Between (2 * oneTrace s A W + twoTrace s A W)
      (2*w*L*l + w*w*L*L) := by
  have one : Between (oneTrace s A W) (L * (l*w)) := by
    rw [← tot]
    apply sumProduct s A _ M _ a
    intro i j
    apply Between.enlarge _ (mul_le_mul_of_nonneg_right (row j) hw)
    rw [← sumScaleR]
    exact Between.sum s _ _ (fun k => (a j k).mul (b k i))
  have two : Between (twoTrace s A W) (L * (L*(w*w))) := by
    rw [← tot]
    apply sumProduct s A _ M _ a
    intro i j
    exact sumProduct s A (fun k v => W j k * W v i) M _ a
      (fun k v => (b j k).mul (b v i))
  unfold Between at *
  grind
end C2

end

section
-- Centered.lean
/- C2. Exact finite part of the one-step estimate. No sign assumption on the
response matrix. The error radii and matrix expansions are analytic inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Std Lean.Grind Lean.Grind.OrderedRing
namespace C2
variable {K E I : Type} [Field K]

def avg (cells : List E) (p f : E → K) : K :=
  addUp cells (fun e => p e * f e)

theorem interchange (s : List E) (t : List I) (p : E → K) (f : E → I → K) :
    avg s p (fun e => addUp t (f e)) =
      addUp t (fun i => avg s p (fun e => f e i)) := by
  unfold avg
  simp only [← sumScale]
  exact swap s t (fun e i => p e * f e i)

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- Summing the axis equations of M H r_b = r_b suffices. Here r i e
is axis incidence, and a b e stands for r_eᵀ H r_b. -/
theorem response (s : List E) (axes : List I) (p : E → K) (a : E → E → K)
    (r : I → E → K) (two : ∀ e, addUp axes (fun i => r i e) = 2)
    (eqs : ∀ b i, avg s p (fun e => r i e * a b e) = r i b) (b : E) :
    avg s p (a b) = 1 := by
  have hh := interchange s axes p (fun e i => r i e * a b e)
  simp only [sumScaleR, two, eqs] at hh
  have eq : avg s p (fun e => 2 * a b e) = 2 * avg s p (a b) := by
    unfold avg
    rw [← sumScale]
    apply sumEq
    intro i
    grind
  grind

/-- Twice the leading term for the true log increment, B = 2β. -/
def centered (s : List E) (p B : E → K) (a : E → E → K) (e : E) : K :=
  addUp s (fun b => p b * B b * a b e) - B e

theorem meanZero (s : List E) (p B : E → K) (a : E → E → K)
    (mass : ∀ b, avg s p (a b) = 1) :
    avg s p (centered s p B a) = 0 := by
  let f := fun e b => p b * B b * a b e
  have distrib : avg s p (centered s p B a) =
      avg s p (fun e => addUp s (f e)) - avg s p B := by
    unfold avg centered f
    rw [← sumMinus]
    apply sumEq
    intro i
    grind
  rw [distrib, interchange]
  have h : ∀ b, avg s p (fun e => f e b) = p b * B b := by
    intro b
    have hm := mass b
    have h1 : avg s p (fun e => f e b) = p b * B b * avg s p (a b) := by
      unfold avg f
      rw [← sumScale]
      apply sumEq
      intro i
      grind
    grind
  rw [sumEq s h]
  unfold avg
  grind

/-- Pointwise reduction from the three local expansions. T includes subtraction
of log p_e. C is the sum of removed diagonal entries of the matrix C. -/
theorem combine (s : List E) (p t : E → K) (a h : E → E → K) (e : E)
    (T G S C rt rg rs : K)
    (tEq : 2*T = -(6*p e + t e) - C + rt)
    (gEq : G = -C - addUp s (fun b => p b*t b*a b e)
                   - 3*addUp s (fun b => p b*p b*h b e) + rg)
    (sEq : S = addUp s (fun b => p b*p b*(h b e - 2*a b e)) + rs) :
    2*T - G - 3*S =
      centered s p (fun b => 6*p b + t b) a e + rt - rg - 3*rs := by
  have aux : addUp s (fun b => p b*(6*p b+t b)*a b e) =
      addUp s (fun b => p b*t b*a b e) +
      (3*addUp s (fun b => p b*p b*h b e) -
       3*addUp s (fun b => p b*p b*(h b e-2*a b e))) := by
    rw [← sumScale, ← sumScale, ← sumMinus, ← sumPlus]
    apply sumEq
    intro i
    grind
  unfold centered
  grind

/-- The probability mean of a centered term plus an error of size R
lies in [-R,R]. The two inequalities are scaled by the total mass m. -/
theorem control (s : List E) (p B d : E → K) (a : E → E → K) (m R : K)
    (hp : ∀ e, 0 ≤ p e) (hm : addUp s p = m)
    (mass : ∀ b, avg s p (a b) = 1)
    (err : ∀ e, -R ≤ d e - centered s p B a e ∧ d e - centered s p B a e ≤ R) :
    -(m*R) ≤ avg s p d ∧ avg s p d ≤ m*R := by
  let f := centered s p B a
  have zero : addUp s (fun e => p e * f e) = 0 := meanZero s p B a mass
  have h₁ : ∀ e, p e * f e - p e * R ≤ p e * d e := by
    intro e
    have h : f e - R ≤ d e := by have := (err e).1; unfold f; grind
    have := mul_le_mul_of_nonneg_left h (hp e)
    grind
  have h₂ : ∀ e, p e * d e ≤ p e * f e + p e * R := by
    intro e
    have h : d e ≤ f e + R := by have := (err e).2; unfold f; grind
    have := mul_le_mul_of_nonneg_left h (hp e)
    grind
  have lo := mono s h₁
  have hi := mono s h₂
  rw [sumMinus,zero,sumScaleR,hm] at lo
  rw [sumPlus,zero,sumScaleR,hm] at hi
  unfold avg
  grind

/-- Conditional finite error theorem, starting at the three primitive
expansions and axis equations. Uniformity of the bounds is a paper result. -/
theorem localDrift (s : List E) (axes : List I) (r : I → E → K)
    (p t T G S C rt rg rs : E → K) (a h : E → E → K) (m R : K)
    (two : ∀ e, addUp axes (fun i => r i e) = 2)
    (eqs : ∀ b i, avg s p (fun e => r i e * a b e) = r i b)
    (hp : ∀ e, 0 ≤ p e) (hm : addUp s p = m)
    (tEq : ∀ e, 2*T e = -(6*p e + t e) - C e + rt e)
    (gEq : ∀ e, G e = -C e - addUp s (fun b => p b*t b*a b e)
                   - 3*addUp s (fun b => p b*p b*h b e) + rg e)
    (sEq : ∀ e, S e = addUp s (fun b => p b*p b*(h b e - 2*a b e)) + rs e)
    (small : ∀ e, (-R ≤ rt e ∧ rt e ≤ R) ∧ (-R ≤ rg e ∧ rg e ≤ R) ∧
                   (-R ≤ rs e ∧ rs e ≤ R)) :
    let d := fun e => 2*T e - G e - 3*S e;
    -(m*(5*R)) ≤ avg s p d ∧ avg s p d ≤ m*(5*R) := by
  apply control s p (fun b => 6*p b + t b) _ a m (5*R) hp hm
    (response s axes p a r two eqs)
  intro e
  have eq := combine s p t a h e (T e) (G e) (S e) (C e) (rt e) (rg e) (rs e)
    (tEq e) (gEq e) (sEq e)
  have := small e
  grind
end C2

end

section
-- Contraction.lean
/- C2. Trace of the finite proxy for a fixed deletion. Entries may have
   either sign. No positive definiteness is needed for this identity. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Std Lean.Grind
namespace C2
variable {K E I : Type} [Field K]

/-- At the intended specialization, mask b is 1 on each ordered pair of
    distinct labels of cell b and zero elsewhere. -/
def incidenceJ (cells : List E) (p : E → K) (mask : E → I → I → K) (i j : I) :=
  addUp cells (fun b => p b * mask b i j)

def inversePairs (labels : List I) (H : I → I → K) (mask : E → I → I → K) (b : E) :=
  addUp labels (fun i => addUp labels (fun j => H i j * mask b j i))

def proxyMatrix (cells : List E) (p : E → K) (mask : E → I → I → K)
    (r : I → K) (a : E → K) (i j : I) :=
  addUp cells (fun b => p b * mask b i j * (r i + r j - a b))

/-- The diagonal identity (HJ)ii = -c i and symmetry suffice to evaluate
    the double sum for tr(H A*). Here r is the deletion incidence vector,
    c i stands for Cii, and a b for the response of cell b. No claim about
    the origin of H or its relation to the original board is encoded. -/
theorem contraction (cells : List E) (labels : List I) (p : E → K)
    (mask : E → I → I → K) (H : I → I → K) (r c : I → K) (a : E → K)
    (hs : ∀ i j, H i j = H j i)
    (ms : ∀ b i j, mask b i j = mask b j i)
    (diagonal : ∀ i, addUp labels (fun j => H i j * incidenceJ cells p mask j i) = -c i) :
    addUp labels (fun i => addUp labels
        (fun j => H i j * proxyMatrix cells p mask r a j i)) =
      -2 * addUp labels (fun i => r i * c i) -
      addUp cells (fun b => p b * inversePairs labels H mask b * a b) := by
  let W := fun i j => H i j * incidenceJ cells p mask j i
  have sym (i j : I) : W i j = W j i := by
    unfold W incidenceJ
    rw [hs i j]
    congr 1
    apply sumEq
    intro b
    rw [ms b j i]
  have first : addUp labels (fun i => addUp labels (fun j => r i * W i j)) =
      (-1) * addUp labels (fun i => r i * c i) := by
    rw [← sumScale]
    apply sumEq
    intro i
    rw [sumScale]
    unfold W
    rw [diagonal]
    grind
  have second : addUp labels (fun i => addUp labels (fun j => r j * W i j)) =
      (-1) * addUp labels (fun i => r i * c i) := by
    rw [swap, ← first]
    apply sumEq
    intro i
    apply sumEq
    intro j
    rw [sym j i]
  let F := fun i j b => p b * (H i j * mask b j i) * a b
  have last : addUp labels (fun i => addUp labels (fun j => addUp cells (F i j))) =
      addUp cells (fun b => p b * inversePairs labels H mask b * a b) := by
    have flip (i : I) := swap labels cells (F i)
    rw [sumEq labels flip, swap]
    unfold F inversePairs
    simp only [sumScaleR, sumScale]
  have splitPair (i j : I) :
      H i j * proxyMatrix cells p mask r a j i =
        r i * W i j + r j * W i j - addUp cells (F i j) := by
    unfold proxyMatrix W incidenceJ F
    simp only [← sumScale]
    rw [← sumPlus, ← sumMinus]
    apply sumEq
    intro b
    grind
  simp only [splitPair, sumMinus, sumPlus]
  rw [first, second, last]
  grind

end C2

end
