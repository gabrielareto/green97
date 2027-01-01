module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

/- Port of lefttosolve2/open-math-agents at 20028a06d74a1aae2a1affd534ae93f51b28ac26,
   Apache-2.0. Statement by @Dugongue with Claude Code, problem by Benoit Cloitre.
   Changes: use modules, split the proof, carry only the count from the statement,
   state the negation directly, remove the conjecture hole from the proof imports. -/
namespace OMA.S_oeis_a000170

open Filter

/-- Placements of `n` nonattacking queens. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {σ : Equiv.Perm (Fin n) //
    ∀ i j : Fin n, i ≠ j → |((σ i : ℕ) : ℤ) - (σ j : ℕ)| ≠ |((i : ℕ) : ℤ) - (j : ℕ)|}
end OMA.S_oeis_a000170

/-- No positive constant gives Cloitre's strong equivalent for the ordinary board. -/
theorem OMA.disproof : ¬ (
    ∃ c : ℝ, 0 < c ∧
      Filter.Tendsto (fun n : ℕ => (OMA.S_oeis_a000170.a n : ℝ) / ((n.factorial : ℝ) / c ^ n))
        Filter.atTop (nhds 1)) := by sorry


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

open Filter Real
theorem Reviewed.negative : ¬ Referencia.fuerte Referencia.cuenta := by sorry
theorem Reviewed.quantitative :
    ∀ t : ℝ, t < Real.sqrt 2 * Real.exp (-(3 : ℝ)/10) →
    ∀ N : ℕ, ∃ j : ℕ, 2 ≤ j ∧ N ≤ 2^j ∧
    t < (Nat.choose (2*2^j) (2^j) : ℝ) * (Referencia.cuenta (2^j) : ℝ)^2 /
          (Referencia.cuenta (2*2^j) : ℝ) := by sorry
theorem Reviewed.bound {c K : ℝ} (hc : 0 < c) (hk : 0 < K)
    (fit : Tendsto (fun n : ℕ => (Referencia.cuenta n : ℝ) / ((n.factorial : ℝ) / c ^ n))
      atTop (nhds K)) : Real.sqrt 2 * exp (-(3 : ℝ)/10) ≤ K := by sorry
