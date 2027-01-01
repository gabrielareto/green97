import Std
/- The remaining dyadic sizes have the form 6m+2, m ≥ 1.
   In zero-based coordinates, use odd columns in order, then
   2, 0, 6, 8, ..., 6m, 4. -/
namespace SeisDos

def col (m i : Nat) : Nat :=
  if i < 3*m+1 then 2*i+1
  else if i = 3*m+1 then 2
  else if i = 3*m+2 then 0
  else if i = 6*m+1 then 4
  else 2*(i-(3*m+1))+2

theorem acotada {m i : Nat} (hm : 1 ≤ m) (hi : i < 6*m+2) :
    col m i < 6*m+2 := by unfold col; (repeat' split) <;> omega

set_option maxHeartbeats 1500000 in
theorem separada {m i j : Nat} (hm : 1 ≤ m) (hi : i < 6*m+2) (hj : j < 6*m+2)
    (hne : i ≠ j) :
    col m i ≠ col m j ∧
    (col m i : Int) - i ≠ (col m j : Int) - j ∧
    (col m i : Int) + i ≠ (col m j : Int) + j := by
  unfold col
  (repeat' split) <;> omega

def indice (m : Nat) (hm : 1 ≤ m) (i : Fin (6*m+2)) : Fin (6*m+2) :=
  ⟨col m i.val, acotada hm i.isLt⟩

theorem biy {m : Nat} (hm : 1 ≤ m) {i j : Fin (6*m+2)}
    (h : indice m hm i = indice m hm j) : i = j := by
  apply Fin.ext
  exact Classical.byContradiction fun ne =>
    (separada hm i.isLt j.isLt ne).1 (congrArg Fin.val h)

theorem legal {m : Nat} (hm : 1 ≤ m) {i j : Fin (6*m+2)}
    (hne : i ≠ j) :
    ((indice m hm i).val : Int) - i.val ≠ ((indice m hm j).val : Int) - j.val ∧
    ((indice m hm i).val : Int) + i.val ≠ ((indice m hm j).val : Int) + j.val :=
  (separada hm i.isLt j.isLt (fun h => hne (Fin.ext h))).2

end SeisDos
#print axioms SeisDos.legal
#print axioms SeisDos.biy
