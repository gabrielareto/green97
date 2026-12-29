import Std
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
