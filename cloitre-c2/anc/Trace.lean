import Proxy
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
