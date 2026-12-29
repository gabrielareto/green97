/- Finite sums and absolute values, adapted from the earlier queens Matrix.lean. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
namespace G2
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

variable [DecidableLE R]

def mag (x : R) : R := if 0 ≤ x then x else -x

theorem positive (x : R) : 0 ≤ mag x := by unfold mag; split <;> grind

theorem twoSides {x c : R} : mag x ≤ c ↔ -c ≤ x ∧ x ≤ c := by
  unfold mag
  split <;> grind

theorem triangle (x y : R) : mag (x+y) ≤ mag x + mag y := by
  have h := (twoSides (x := x) (c := mag x)).mp (by grind)
  have k := (twoSides (x := y) (c := mag y)).mp (by grind)
  apply twoSides.mpr
  grind

theorem magTimes (x y : R) : mag (x*y) ≤ mag x * mag y := by
  apply twoSides.mpr
  by_cases a : 0 ≤ x <;> by_cases b : 0 ≤ y
  · have := mul_nonneg a b; simp [mag, a, b]; grind
  · have := mul_nonneg a (show 0 ≤ -y by grind); simp [mag, a, b]; grind
  · have := mul_nonneg (show 0 ≤ -x by grind) b; simp [mag, a, b]; grind
  · have := mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -y by grind); simp [mag, a, b]; grind

theorem sumMag (s : List I) (f : I → R) :
    mag (addUp s f) ≤ addUp s (fun i => mag (f i)) := by
  induction s with
  | nil => simp only [addUp]; unfold mag; grind
  | cons i t ih =>
    have ht := triangle (f i) (addUp t f)
    simp only [addUp]
    grind

end G2
