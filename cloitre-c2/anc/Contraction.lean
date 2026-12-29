import Sums
/- C2. Trace of the finite proxy for a fixed deletion. Entries may have
   either sign. No positive definiteness is needed for this identity. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Std Lean.Grind
namespace C2
variable {K E I : Type} [Field K]

/-- At the intended specialization, mask b is 1 on each ordered pair of
    distinct labels of cell b and zero elsewhere. -/
def incidenceJ (cells : List E) (p : E → K) (mask : E → I → I → K) (i j : I) :=
  addUp cells (fun b => p b * mask b i j)

def inversePairs (labels : List I) (H : I → I → K) (mask : E → I → I → K) (b : E) :=
  addUp labels (fun i => addUp labels (fun j => H i j * mask b j i))

def proxyMatrix (cells : List E) (p : E → K) (mask : E → I → I → K)
    (r : I → K) (a : E → K) (i j : I) :=
  addUp cells (fun b => p b * mask b i j * (r i + r j - a b))

/-- The diagonal identity (HJ)ii = -c i and symmetry suffice to evaluate
    the double sum for tr(H A*). Here r is the deletion incidence vector,
    c i stands for Cii, and a b for the response of cell b. No claim about
    the origin of H or its relation to the original board is encoded. -/
theorem contraction (cells : List E) (labels : List I) (p : E → K)
    (mask : E → I → I → K) (H : I → I → K) (r c : I → K) (a : E → K)
    (hs : ∀ i j, H i j = H j i)
    (ms : ∀ b i j, mask b i j = mask b j i)
    (diagonal : ∀ i, addUp labels (fun j => H i j * incidenceJ cells p mask j i) = -c i) :
    addUp labels (fun i => addUp labels
        (fun j => H i j * proxyMatrix cells p mask r a j i)) =
      -2 * addUp labels (fun i => r i * c i) -
      addUp cells (fun b => p b * inversePairs labels H mask b * a b) := by
  let W := fun i j => H i j * incidenceJ cells p mask j i
  have sym (i j : I) : W i j = W j i := by
    unfold W incidenceJ
    rw [hs i j]
    congr 1
    apply sumEq
    intro b
    rw [ms b j i]
  have first : addUp labels (fun i => addUp labels (fun j => r i * W i j)) =
      (-1) * addUp labels (fun i => r i * c i) := by
    rw [← sumScale]
    apply sumEq
    intro i
    rw [sumScale]
    unfold W
    rw [diagonal]
    grind
  have second : addUp labels (fun i => addUp labels (fun j => r j * W i j)) =
      (-1) * addUp labels (fun i => r i * c i) := by
    rw [swap, ← first]
    apply sumEq
    intro i
    apply sumEq
    intro j
    rw [sym j i]
  let F := fun i j b => p b * (H i j * mask b j i) * a b
  have last : addUp labels (fun i => addUp labels (fun j => addUp cells (F i j))) =
      addUp cells (fun b => p b * inversePairs labels H mask b * a b) := by
    have flip (i : I) := swap labels cells (F i)
    rw [sumEq labels flip, swap]
    unfold F inversePairs
    simp only [sumScaleR, sumScale]
  have splitPair (i j : I) :
      H i j * proxyMatrix cells p mask r a j i =
        r i * W i j + r j * W i j - addUp cells (F i j) := by
    unfold proxyMatrix W incidenceJ F
    simp only [← sumScale]
    rw [← sumPlus, ← sumMinus]
    apply sumEq
    intro b
    grind
  simp only [splitPair, sumMinus, sumPlus]
  rw [first, second, last]
  grind

end C2
