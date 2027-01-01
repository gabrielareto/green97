import DyadicBound
open OMA.S_oeis_a000170
-- Altered specification omits one of the two integer diagonals.
example {n : ℕ} (p : Equiv.Perm (Fin n)) :
    Function.Injective (fun i => ((p i).val : ℤ) - (i.val : ℤ)) ↔
    ∀ i j : Fin n, i ≠ j →
      |((p i : ℕ) : ℤ) - (p j : ℕ)| ≠ |((i : ℕ) : ℤ) - (j : ℕ)| :=
  Puente.predicado p
