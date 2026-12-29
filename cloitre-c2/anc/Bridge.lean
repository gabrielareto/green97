import Dyadic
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
