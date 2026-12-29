import Sums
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
