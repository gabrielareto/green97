import G2.Base
/- Finite event bounds for Lemma 8, valid with one-sided support.

   Arithmetic midpoint tangent bounds suffice for a Pinsker-type inequality
   with a looser constant. This avoids square roots and integration.
   The two hypotheses on log are required only on the positive half-line. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
namespace G2
variable {R I : Type} [Field R]

def info (log : R → R) (x y : R) := x * log (x/y) - x + y

def kl (log : R → R) (s : List I) (p q : I → R) :=
  addUp s (fun i => p i * log (p i / q i))

def event (s : List I) (p : I → R) (E : I → Bool) :=
  addUp s (fun i => if E i then p i else 0)

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

structure LogLaw (log : R → R) : Prop where
  quot (x y : R) (hx : 0 < x) (hy : 0 < y) : log (x/y) = log x - log y
  tangent (x : R) (hx : 0 < x) : log x ≤ x - 1

variable {log : R → R}

theorem pinCancel {x y : R} (hy : 0 < y) : (x/y)*y = x := by
  have h := Field.mul_inv_cancel (show y ≠ 0 by grind)
  rw [Field.div_eq_mul_inv]
  calc
    _ = x*(y*y⁻¹) := by grind
    _ = x := by rw [h]; grind

theorem pinSquare (x : R) : 0 ≤ x*x := by
  have := sq_nonneg (a:=x)
  grind

theorem pinLower (law : LogLaw log) {x y : R} (hx : 0 < x) (hy : 0 < y) :
    x-y ≤ x*(log x - log y) := by
  have eq : y/x*x = y := pinCancel hx
  have hp : 0 < y/x := by
    by_cases h : 0 < y/x
    · exact h
    · have := mul_nonneg (show 0 ≤ -(y/x) by grind) (show 0 ≤ x by grind)
      grind
  have h := law.tangent (y/x) hp
  rw [law.quot y x hy hx] at h
  have := mul_le_mul_of_nonneg_right h (show 0 ≤ x by grind)
  grind

-- x = 0 allows y = 0. No particular value of log 0 is required.
theorem infoNonneg (law : LogLaw log) {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : 0 < x → 0 < y) : 0 ≤ info log x y := by
  unfold info
  by_cases hp : 0 < x
  · rw [law.quot x y hp (hs hp)]
    have := pinLower law hp (hs hp)
    grind
  · have h0 : x = 0 := by grind
    rw [h0]
    grind

-- Add the lower tangents at x/m and m/y, where m=(x+y)/2.
theorem infoTriangular (law : LogLaw log) {x y : R} (hx : 0 ≤ x) (_hy : 0 ≤ y)
    (hs : 0 < x → 0 < y) : (x-y)*(x-y) ≤ 2*(x+y)*info log x y := by
  unfold info
  by_cases hp : 0 < x
  · have hq := hs hp
    rw [law.quot x y hp hq]
    let m := (x+y)/2
    have hm : m*2 = x+y := pinCancel (show (0:R) < 2 by grind)
    have hmp : 0 < m := by grind
    have h1 := mul_le_mul_of_nonneg_left (pinLower law hp hmp) (show 0 ≤ m by grind)
    have h2 := mul_le_mul_of_nonneg_left (pinLower law hmp hq) hx
    calc
      _ = 4*((x-m)*m + (m-y)*x - m*x + m*y) + (x+y-m*2)*(x+y-m*2) := by grind
      _ = 4*((x-m)*m + (m-y)*x - m*x + m*y) := by rw [hm]; grind
      _ ≤ 4*((x*(log x - log m))*m + (m*(log m - log y))*x - m*x + m*y) := by grind
      _ = 2*(m*2)*(x*(log x - log y) - x + y) := by grind
      _ = _ := by rw [hm]
  · have h0 : x = 0 := by grind
    rw [h0]
    have := pinSquare y
    grind

theorem infoBound (law : LogLaw log) {x y : R} (hx : 0 ≤ x) (hX : x ≤ 1)
    (hy : 0 < y) (hY : y ≤ 1) : (x-y)*(x-y) ≤ 4*info log x y := by
  have hy0 : 0 ≤ y := by grind
  have h := infoTriangular law hx hy0 (fun _ => hy)
  have he := infoNonneg law hx hy0 (fun _ => hy)
  have hm := mul_le_mul_of_nonneg_right (show 2*(x+y) ≤ 4 by grind) he
  grind

theorem pinDual (law : LogLaw log) {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : 0 < x → 0 < y) (t : R) :
    2*t*(x-y) ≤ t*t*(x+y) + 2*info log x y := by
  by_cases hp : 0 < x+y
  · have h := infoTriangular law hx hy hs
    have hsquare := pinSquare (t*(x+y)-(x-y))
    apply (mul_le_mul_iff_of_pos_left hp).mp
    grind
  · have h := infoNonneg law hx hy hs
    have ex : x = 0 := by grind
    have ey : y = 0 := by grind
    rw [ex,ey] at h ⊢
    grind

-- The two signs center the event. For probability mass functions the
-- centered difference sums to twice the original event difference.
theorem pinSign (law : LogLaw log) {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : 0 < x → 0 < y) (t : R) (b : Bool) :
    2*t*(2*((if b then x else 0) - (if b then y else 0)) - (x-y))
      ≤ t*t*(x+y) + 2*info log x y := by
  cases b
  · have := pinDual law hx hy hs (-t)
    simp
    grind
  · have := pinDual law hx hy hs t
    simp
    grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem infoSum (log : R → R) (s : List I) (p q : I → R) (hP : addUp s p = 1)
    (hQ : addUp s q = 1) : addUp s (fun i => info log (p i) (q i)) = kl log s p q := by
  unfold info kl
  rw [sumPlus, sumMinus, hP, hQ]
  grind

-- A Pinsker-type inequality. The constant here is 1, compared with the
-- optimal 1/2 for natural logarithms. A repeated list index is a repeated atom.
theorem eventKL (law : LogLaw log) (s : List I) (p q : I → R) (E : I → Bool)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hs : ∀ i, 0 < p i → 0 < q i)
    (hP : addUp s p = 1) (hQ : addUp s q = 1) :
    (event s p E - event s q E)*(event s p E - event s q E) ≤ kl log s p q := by
  let t := event s p E - event s q E
  have h := mono s (fun i => pinSign law (hp i) (hq i) (hs i) t (E i))
  rw [sumScale, sumMinus, sumScale, sumMinus, sumMinus,
      sumPlus, sumScale, sumPlus, sumScale, infoSum log s p q hP hQ, hP, hQ] at h
  change 2*t*(2*(event s p E - event s q E)-(1-1)) ≤
      t*t*(1+1) + 2*kl log s p q at h
  unfold t at h
  grind

theorem klNonneg (law : LogLaw log) (s : List I) (p q : I → R)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hs : ∀ i, 0 < p i → 0 < q i)
    (hP : addUp s p = 1) (hQ : addUp s q = 1) : 0 ≤ kl log s p q := by
  let E := fun _ : I => true
  exact le_trans (pinSquare _) (eventKL law s p q E hp hq hs hP hQ)

end G2
