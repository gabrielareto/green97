module
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Data.Fintype.Perm

@[expose] public section

/- Apache-2.0. Ordinary-board count in absolute-distance form, following
   @Dugongue with Claude Code, Left to Solve A000170. Finite profile
   convention adapted from @bigdegenenergy, Green97 R3. See SOURCES.md. -/
namespace SimkinAB
noncomputable section
open Real Filter Finset
open scoped Topology

/-- Each permutation gives one placement, without quotient by symmetry. -/
def Q (n : ℕ) : ℕ :=
  Nat.card {σ : Equiv.Perm (Fin n) //
    ∀ i j : Fin n, i ≠ j → |((σ i : ℕ) : ℤ) - (σ j : ℕ)| ≠ |((i : ℕ) : ℤ) - (j : ℕ)|}

/-- Exponential rate on the entire sequence, in Simkin's sign convention. -/
def rate (c : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (Q n : ℝ)^((1:ℝ)/n) / n) atTop (𝓝 (exp (-c)))

def slack {n : ℕ} (p : Fin n → Fin n → ℝ) (k : ℕ) : ℝ :=
  1 - ∑ i, ∑ j, if i.val + j.val = k then p i j else 0

/-- Reflection identifies the two diagonal families. -/
def admissible {n : ℕ} (p : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j, 0 < p i j) ∧ (∀ i, ∑ j, p i j = 1) ∧ (∀ j, ∑ i, p i j = 1) ∧
  (∀ i j, p i (Fin.rev j) = p i j) ∧ (∀ k : ℕ, 0 < slack p k)

def cost {n : ℕ} (p : Fin n → Fin n → ℝ) : ℝ :=
  3 + ((∑ i, ∑ j, p i j * log (n * p i j)) +
    2 * ∑ k ∈ range (2*n), slack p k * log (slack p k)) / n

/-- The parameter used in both results exists and is unique. -/
theorem rate_unique : ∃! c : ℝ, rate c := by sorry

/-- A. A minimum on the strict symmetric domain at every indicated size. -/
theorem approximation :
    ∃ c : ℝ, rate c ∧ ∀ n : ℕ, 1224 ≤ n →
      ∃ q : Fin n → Fin n → ℝ, admissible q ∧
        (∀ p : Fin n → Fin n → ℝ, admissible p → cost q ≤ cost p) ∧
        0 ≤ cost q - c ∧ cost q - c ≤ 2 * exp 760 / (3*(n:ℝ)^2) := by sorry

/-- B. The exponent is allowed to vary with n. -/
theorem polynomial :
    ∃ c : ℝ, rate c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ β : ℝ, 1/2 ≤ β ∧ β ≤ 312+2*exp 532+exp 456 ∧
        (Q n : ℝ) = (n*exp (-c))^n * (n:ℝ)^β := by sorry

/-- B. Explicit eventual bounds, including the lower constant. -/
theorem bounds (c : ℝ) (hc : rate c) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (n*exp (-c))^n * Real.sqrt n * Real.sqrt (4*Real.pi) * exp (-3/10-ε) ≤
        (Q n : ℝ) ∧ (Q n : ℝ) ≤
        (n*exp (-c))^n * (n:ℝ)^(312+2*exp 532+exp 456) := by sorry

/-- B. The signed logarithmic remainder for all sufficiently large n. -/
theorem logarithmic (c : ℝ) (hc : rate c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < Q n ∧
      log n / 2 ≤ log (Q n) - n*(log n-c) ∧
      log (Q n) - n*(log n-c) ≤ (312+2*exp 532+exp 456)*log n := by sorry

end
end SimkinAB
