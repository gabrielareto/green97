module
public import MassT
public import Encode
public import Cancel
public import FinishT

@[expose] public section

/- Apache-2.0. Module adaptation for the Simkin bounds. See SOURCES.md for origins and changes. -/
open Real Finset QueensEntropy SimkinDynamic
open scoped BigOperators Classical
noncomputable section
namespace Timed
variable {n : ℕ} [NeZero n]
set_option linter.unusedSectionVars false
variable (d : Data n) (U : Board n) (t : Fin n)

lemma step_eq (τ : Times n) :
    step d U t τ = (∑ e, activeZ d U t τ e) -
       ∑ i, bit (τ i = t) * log (z d U t τ (pos U i)) := by
  unfold step charge activeZ
  rw [sum_sub_distrib]
  congr 1
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  have E' (j : Fin n) : event pos (toLex (t,(i,j))) (U,τ) ↔ U.val i = j ∧ τ i = t := by
    change (∃ k, (k,U.val k) = (i,j) ∧ τ k = t) ↔ _
    simp [and_assoc]
  simp only [E']
  by_cases hi : τ i = t
  · simp [hi,bit,pos]
  · simp [hi,bit]

theorem one_step : (𝔼 τ : Times n, step d U t τ) ≤ stage d U t := by
  apply le_trans _ (cancel d U t)
  have H := sum_le_sum (s:=univ) (fun i _ => log_lower d U t i)
  rw [← sum_div,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at H
  have hn := np n
  have hc := d.hc
  have ht : (n:ℝ)*(d.a / n / d.c / d.c) = d.a/d.c^2 := by field_simp
  rw [ht,div_le_iff₀ hn] at H
  simp only [step_eq,expect_sub_distrib]
  rw [le_div_iff₀ hn,expect_sum_comm (f:=fun τ i => bit (τ i = t) * log (z d U t τ (pos U i))),
      expect_sum_comm (f:=fun τ i => lmain d U t τ i)]
  linarith only [mass d U t,H]

theorem accounting [Nonempty (Board n)] :
    log (Green97.numQueens n) + n * log n ≤ 𝔼 V : Board n, ∑ r : Fin n, stage d V r := by
  exact (encode d).trans (expect_le_expect (fun V _ => sum_le_sum (fun r _ => one_step d V r)))

def exponent : ℝ := K (exp (4*76)) (exp (-76))

open Filter Green97 Border
theorem log_count [Nonempty (Board n)] (hn : 1224 ≤ n) :
    log (numQueens n) ≤ n * (log n - Border.alpha) + exponent * log n :=
  log_upper hn (fun d => accounting d)

theorem count (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (n*exp (-Border.alpha))^n * Real.sqrt n * Real.sqrt (4*Real.pi) * exp (-3/10-ε) ≤
        (numQueens n : ℝ) ∧
      (numQueens n : ℝ) ≤
        (n*exp (-Border.alpha))^n * (n:ℝ)^exponent := by
  refine bilateral ?_ ε he
  intro n nz nb hn d
  exact accounting d

/-- Two-sided bounds for every rate satisfying Simkin's limiting statement. -/
theorem improved {c : ℝ} (hc : Border.rate c) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (n*exp (-c))^n * Real.sqrt n * Real.sqrt (4*Real.pi) * exp (-3/10-ε) ≤
        (numQueens n : ℝ) ∧
      (numQueens n : ℝ) ≤ (n*exp (-c))^n * (n:ℝ)^exponent := by
  rw [Border.rate_unique hc]
  exact count ε he

end Timed
