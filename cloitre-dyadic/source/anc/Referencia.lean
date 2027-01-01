import Mathlib

namespace Referencia

def Legal {n : ℕ} (p : Equiv.Perm (Fin n)) : Prop :=
  Function.Injective (fun i => ((p i).val : ℤ) - (i.val : ℤ)) ∧
  Function.Injective (fun i => ((p i).val : ℤ) + (i.val : ℤ))

noncomputable def cuenta (n : ℕ) : ℕ :=
  Nat.card {p : Equiv.Perm (Fin n) // Legal p}

def fuerte (q : ℕ → ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    |(q n : ℝ) / ((n.factorial : ℝ) / c ^ n) - 1| < ε

def refutacion : Prop := ¬ fuerte cuenta

def duplicacion (q : ℕ → ℕ) : Prop :=
  ∀ t : ℝ, t < Real.sqrt 2 * Real.exp (-(3 : ℝ)/10) →
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    t < (Nat.choose (2*n) n : ℝ) * (q n : ℝ)^2 / (q (2*n) : ℝ)

def transferencia : Prop :=
  ∀ F S Q W a u ε b t : ℝ,
  0 < F → 0 ≤ a → a ≤ 1 → W = Q*u →
  (1-ε)*(1-b)*a*F ≤ W → W ≤ (1+ε)*Real.exp b*a*F →
  0 ≤ ε → ε ≤ t → 0 ≤ b → b ≤ t → Real.exp b - 1 ≤ t →
  |1-a| ≤ t → |1-u| ≤ t → |S-F| ≤ t*F → 6*t ≤ 1 →
  |Q-S| ≤ 42*t*|S|

end Referencia
