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
