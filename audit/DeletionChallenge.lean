/- Frozen comparison questions only. Intentional holes are excluded from proof imports.
   Adapted from C2 at ccdf9a42, including the cited local tests from Zihanbubu with Codex by ChatGPT via Codex.
   These regression targets share provenance with the proofs. -/
import Std

set_option autoImplicit false

section
open Std Lean.Grind
attribute [local instance] Semiring.natCast
namespace Deletion
abbrev Cell := Int × Int
inductive Side where
  | row | col | diff | add
  deriving DecidableEq
open Side
def coord (b : Cell) : Side → Int
  | row => b.1
  | col => b.2
  | diff => b.1 - b.2
  | add => b.1 + b.2
theorem pairUnique {i j : Side} (hne : i ≠ j) {b e : Cell}
    (hi : coord b i = coord e i) (hj : coord b j = coord e j) : b = e := by sorry
inductive Contact where
  | miss | one (i : Side) | self
  deriving DecidableEq
def contact (b e : Cell) : Contact :=
  if b = e then .self
  else if coord b row = coord e row then .one row
  else if coord b col = coord e col then .one col
  else if coord b diff = coord e diff then .one diff
  else if coord b add = coord e add then .one add
  else .miss
def hit (k : Contact) (i : Side) : Bool :=
  match k with
  | .miss => false
  | .one j => decide (i = j)
  | .self => true
theorem hit_iff (b e : Cell) (i : Side) :
    hit (contact b e) i = true ↔ coord b i = coord e i := by sorry
def sides : List Side := [row,col,diff,add]
def survivingPairs (k : Contact) : List (Side × Side) :=
  (sides.flatMap fun i => sides.map fun j => (i,j)).filter
    (fun ij => decide (ij.1 ≠ ij.2) && !hit k ij.1 && !hit k ij.2)
theorem six (i : Side) : (survivingPairs (.one i)).length = 6 := by sorry
variable {R : Type} [Field R]
def total {α : Type} (f : α → R) : List α → R
  | [] => 0
  | a :: xs => f a + total f xs
def lab (k : Contact) (v : R) (i : Side) : R := if hit k i then v else 0
def four (k : Contact) (v : R) : R :=
  lab k v row + lab k v col + lab k v diff + lab k v add
def same (k : Contact) (v : R) : R := if k = .self then v else 0
def lost (k : Contact) (v : R) : R := if k = .miss then 0 else v
def keepPairLoss (k : Contact) (v : R) (i j : Side) : R :=
  if hit k i || hit k j then 0 else lost k v
def lostNorm (k : Contact) (p : R) : R :=
  if k = .miss then 0 else total (fun _ => (-p)*(-p)) (survivingPairs k)
def linearChange (k : Contact) (q : R) (i j : Side) : R :=
  (if k = .miss then q else 0) - keepPairLoss k 1 i j
theorem proxyError (k : Contact) (a : R) {i j : Side} (hne : i ≠ j) :
    (lab k (1:R) i + lab k (1:R) j - a) - linearChange k (four k 1-a) i j =
      lost k (four k 1-a) - 2*same k 1 := by sorry
def own (w : Cell → R) (b : Cell) (es : List Cell) : R :=
  total (fun e => same (contact b e) (w e)) es
def load (w : Cell → R) (b : Cell) (i : Side) (es : List Cell) : R :=
  total (fun e => lab (contact b e) (w e) i) es
def U (w : Cell → R) (b : Cell) (es : List Cell) : R :=
  total (fun e => four (contact b e) (w e)) es
theorem massRemoved (w : Cell → R) (b : Cell) (es : List Cell)
    (nd : es.Nodup) (hb : b ∈ es) :
    total (fun e => lost (contact b e) (w e)) es = U w b es - 3*w b := by sorry
theorem pairMass (w : Cell → R) (b : Cell) (es : List Cell)
    (nd : es.Nodup) (hb : b ∈ es) {i j : Side} (hne : i ≠ j) :
    total (fun e => keepPairLoss (contact b e) (w e) i j) es =
      U w b es - load w b i es - load w b j es - 2*w b := by sorry
def sq (w : Cell → R) (b : Cell) : R := w b * w b
def lossTrace (w : Cell → R) (es : List Cell) (e : Cell) : R :=
  total (fun b => lostNorm (contact b e) (w b)) es
theorem squareAt (w : Cell → R) (e : Cell) (es : List Cell)
    (nd : es.Nodup) (he : e ∈ es) :
    lossTrace w es e = 6 * (U (sq w) e es - 4 * sq w e) := by sorry
theorem squareAverage (w : Cell → R) (es : List Cell) (nd : es.Nodup) :
    total (fun e => w e * lossTrace w es e) es =
      6 * total (fun b => sq w b * U w b es) es -
      24 * total (fun b => sq w b * w b) es := by sorry
end Deletion
end
