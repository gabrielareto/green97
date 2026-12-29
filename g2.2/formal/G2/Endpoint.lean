import G2.Base
/- The endpoint spectral implication over a linearly ordered field.
   The Hessian gap is a hypothesis, the centred contraction is a conclusion.
   The lists are the row and column index sets (same index type). -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
namespace G2.Endpoint
variable {R I : Type} [Field R]
def sq (s : List I) (x : I → R) : R := addUp s (fun i => x i*x i)
def act (s : List I) (p : I → I → R) (x : I → R) (i : I) : R :=
  addUp s (fun j => p i j * x j)
def block (s : List I) (p : I → I → R) (u v : I → R) : R :=
  sq s u + sq s v + 2 * addUp s (fun i => u i * act s p v i)
def gap [LE R] (s : List I) (p : I → I → R) (δ : R) : Prop :=
  ∀ u v, addUp s u = addUp s v → δ * (sq s u + sq s v) ≤ block s p u v

theorem preserves (s : List I) (p : I → I → R)
    (col : ∀ j, addUp s (fun i => p i j) = 1) (x : I → R) :
    addUp s (act s p x) = addUp s x := by
  unfold act
  rw [swap s s (fun i j => p i j * x j)]
  apply sumEq
  intro j
  rw [sumScaleR, col]
  grind

theorem scaledSq (s : List I) (x : I → R) (c : R) :
    sq s (fun i => c * x i) = (c*c) * sq s x := by
  unfold sq
  rw [← sumScale]
  apply sumEq
  intro i
  grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem squares (s : List I) (a : R) : 0 ≤ addUp s (fun _ => a*a) := by
  induction s with
  | nil => simp only [addUp]; grind
  | cons i l ih =>
    have := sq_nonneg (a:=a)
    simp only [addUp]
    grind

theorem test (s : List I) (p : I → I → R)
    (col : ∀ j, addUp s (fun i => p i j) = 1)
    (δ : R) (lt : δ < 1) (bound : gap s p δ)
    (x : I → R) (hx : addUp s x = 0) :
    sq s (act s p x) ≤ ((1-δ)*(1-δ))*sq s x := by
  let c := -(1-δ)
  have hc : addUp s (act s p x) = addUp s (fun j => c*x j) := by
    rw [preserves s p col, sumScale, hx]
    grind
  have mixed : addUp s (fun i => act s p x i * act s p (fun j => c*x j) i)
      = c * sq s (act s p x) := by
    unfold sq
    rw [← sumScale]
    apply sumEq
    intro i
    have sc : act s p (fun j => c*x j) i = c * act s p x i := by
      unfold act
      rw [← sumScale]
      apply sumEq
      intro j
      grind
    rw [sc]
    grind
  have h := bound _ _ hc
  unfold block at h
  rw [mixed, scaledSq] at h
  apply (mul_le_mul_iff_of_pos_left (show 0 < 1-δ by grind)).mp
  unfold c at h
  grind

theorem subtractMean (s : List I) (t : R) (ht : addUp s (fun _ => t) = 1)
    (x : I → R) : addUp s (fun i => x i - t * addUp s x) = 0 ∧
    sq s (fun i => x i - t * addUp s x) ≤ sq s x := by
  have mass : addUp s (fun _ => t * addUp s x) = addUp s x := by
    rw [sumScaleR, ht]
    grind
  constructor
  · rw [sumMinus,mass]
    grind
  · let a := t * addUp s x
    have e : sq s (fun i => x i - a) =
        sq s x - 2*a*addUp s x + addUp s (fun _ => a*a) := by
      unfold sq
      rw [← sumScale, ← sumMinus, ← sumPlus]
      apply sumEq
      intro i
      grind
    have ha : addUp s (fun _ => a*a) = addUp s x * a := by
      rw [sumScaleR,show addUp s (fun _ => a) = addUp s x from mass]
    have hn := squares s a
    rw [e]
    grind

theorem contraction (s : List I) (t : R) (ht : addUp s (fun _ => t) = 1)
    (p : I → I → R) (row : ∀ i, addUp s (p i) = 1)
    (col : ∀ j, addUp s (fun i => p i j) = 1)
    (δ : R) (lt : δ < 1) (bound : gap s p δ) (x : I → R) :
    sq s (act s (fun i j => p i j - t) x) ≤ (1-δ)*(1-δ) * sq s x := by
  let y := fun i => x i - t * addUp s x
  have cent : act s (fun i j => p i j - t) x = act s p y := by
    funext i
    unfold act y
    have h : addUp s (fun j => p i j * (t * addUp s x)) =
        addUp s (fun j => t * x j) := by
      rw [sumScaleR,row,sumScale]
      grind
    calc
      _ = addUp s (fun j => p i j * x j - t * x j) := by apply sumEq; intro j; grind
      _ = addUp s (fun j => p i j * x j - p i j * (t * addUp s x)) := by
        rw [sumMinus,sumMinus,h]
      _ = _ := by apply sumEq; intro j; grind
  obtain ⟨hy,hq⟩ := subtractMean s t ht x
  rw [cent]
  have h := test s p col δ lt bound y hy
  have hr := mul_le_mul_of_nonneg_left hq (mul_nonneg (show 0 ≤ 1-δ by grind)
                                                     (show 0 ≤ 1-δ by grind))
  exact le_trans h hr
end G2.Endpoint
