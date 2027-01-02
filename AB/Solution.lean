module
public import Corollary
public import Approx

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

private theorem transfer (c : ℝ) : rate c ↔ Border.rate c := by
  change Tendsto (fun n : ℕ => (OMA.S_oeis_a000170.a n : ℝ)^((1:ℝ)/n) / n)
    atTop (𝓝 (exp (-c))) ↔ _
  simp only [Border.rate,Green97.counts]

private theorem count_eq (n : ℕ) : Q n = Green97.numQueens n := Green97.counts n

private theorem k_eq : Timed.exponent = 312+2*exp 532+exp 456 := by
  unfold Timed.exponent Timed.K
  rw [log_exp, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
    mul_div_assoc, ← exp_sub, ← exp_sub]
  norm_num

/-- The parameter used in both results exists and is unique. -/
theorem rate_unique : ∃! c : ℝ, rate c := by
  exact ⟨Border.alpha,(transfer _).mpr Border.simkin_rate,
    fun c hc => Border.rate_unique ((transfer c).mp hc)⟩

/-- A. A minimum on the strict symmetric domain at every indicated size. -/
theorem approximation :
    ∃ c : ℝ, rate c ∧ ∀ n : ℕ, 1224 ≤ n →
      ∃ q : Fin n → Fin n → ℝ, admissible q ∧
        (∀ p : Fin n → Fin n → ℝ, admissible p → cost q ≤ cost p) ∧
        0 ≤ cost q - c ∧ cost q - c ≤ 2 * exp 760 / (3*(n:ℝ)^2) := by
  refine ⟨Border.alpha,(transfer _).mpr Border.simkin_rate,?_⟩
  intro n hn
  obtain ⟨x,hx,feas,ident,_,hmin,_⟩ := Border.Approx.witness hn
  have E : Border.K = exp 760 := by
    unfold Border.K
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← exp_sub]
    norm_num
  have h := Border.Approx.improved hn hx
  rw [E] at h
  have eq : cost (Border.Approx.matrix x) = Border.Approx.A x := ident
  refine ⟨Border.Approx.matrix x,feas,?_,?_⟩
  · intro p hp
    rw [eq]
    exact hmin p hp
  · rw [eq]
    exact h

/-- B. The exponent is allowed to vary with n. -/
theorem polynomial :
    ∃ c : ℝ, rate c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ β : ℝ, 1/2 ≤ β ∧ β ≤ 312+2*exp 532+exp 456 ∧
        (Q n : ℝ) = (n*exp (-c))^n * (n:ℝ)^β := by
  obtain ⟨c,hc,h⟩ := Timed.main
  refine ⟨c,(transfer c).mpr hc,?_⟩
  rw [← eventually_atTop]
  simp only [count_eq, ← k_eq]
  exact h

/-- B. Explicit eventual bounds, including the lower constant. -/
theorem bounds (c : ℝ) (hc : rate c) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (n*exp (-c))^n * Real.sqrt n * Real.sqrt (4*Real.pi) * exp (-3/10-ε) ≤
        (Q n : ℝ) ∧ (Q n : ℝ) ≤
        (n*exp (-c))^n * (n:ℝ)^(312+2*exp 532+exp 456) := by
  rw [← eventually_atTop]
  simp only [count_eq, ← k_eq]
  exact Timed.improved ((transfer c).mp hc) ε he

/-- B. The signed logarithmic remainder for all sufficiently large n. -/
theorem logarithmic (c : ℝ) (hc : rate c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < Q n ∧
      log n / 2 ≤ log (Q n) - n*(log n-c) ∧
      log (Q n) - n*(log n-c) ≤ (312+2*exp 532+exp 456)*log n := by
  rw [← eventually_atTop]
  simp only [count_eq, ← k_eq]
  exact Timed.two_sided ((transfer c).mp hc)

end
end SimkinAB
#print axioms SimkinAB.rate_unique
#print axioms SimkinAB.approximation
#print axioms SimkinAB.polynomial
#print axioms SimkinAB.bounds
#print axioms SimkinAB.logarithmic
