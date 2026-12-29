import Sums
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
