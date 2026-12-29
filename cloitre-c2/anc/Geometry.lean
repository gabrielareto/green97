import Std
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
