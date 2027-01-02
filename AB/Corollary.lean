module
public import CountT

@[expose] public section

/- Apache-2.0. Module adaptation for the Simkin bounds. See SOURCES.md for origins and changes. -/
/- Explicit polynomial remainder. The exponent is allowed to vary with n. -/
open Real Filter Green97 Border
noncomputable section
namespace Timed

def remainder (c : ℝ) (n : ℕ) := log (numQueens n) - n*(log n-c)
theorem two_sided {c : ℝ} (hc : rate c) :
    ∀ᶠ n : ℕ in atTop, 0 < numQueens n ∧
      log n / 2 ≤ remainder c n ∧ remainder c n ≤ exponent * log n := by
  rw [rate_unique hc]
  have dl : 0 < delta := by
    have H : (2:ℝ)/3 ≤ log 2 := by
      convert Real.le_log_one_add_of_nonneg (show 0 ≤ (1:ℝ) by norm_num) using 1 <;> norm_num
    unfold delta; linarith
  filter_upwards [eventually_ge_atTop 1224,Border.log_lower delta dl,
      Border.determinant_lower delta dl] with n hn lo posq
  have hp : 0 < numQueens n := counts n ▸ posq.1
  let : NeZero n := ⟨by omega⟩
  let : Nonempty (QueensEntropy.Board n) := by
    apply Fintype.card_pos_iff.mp
    have eq : numQueens n = Fintype.card (QueensEntropy.Board n) := by
      rw [Fintype.card_subtype]; rfl
    rwa [← eq]
  have hπ := log_nonneg (show (1:ℝ) ≤ 2*π by linarith [two_le_pi])
  unfold remainder
  exact ⟨hp,by linarith only [lo,hπ],by linarith only [log_count hn]⟩

theorem formula {c : ℝ} (hc : rate c) :
    ∀ᶠ n : ℕ in atTop, ∃ β : ℝ, 1/2 ≤ β ∧ β ≤ exponent ∧
      (numQueens n : ℝ) = (n*exp (-c))^n * (n:ℝ)^β := by
  filter_upwards [two_sided hc, eventually_gt_atTop 1] with n h hn
  have h1 : (1:ℝ) < n := by exact_mod_cast hn
  have hp := log_pos h1
  have hn0 := zero_lt_one.trans h1
  have hq : (0:ℝ) < numQueens n := by exact_mod_cast h.1
  refine ⟨remainder c n / log n, (le_div_iff₀ hp).mpr ?_, (div_le_iff₀ hp).mpr h.2.2, ?_⟩
  · linarith only [h.2.1]
  · apply Real.log_injOn_pos (show (numQueens n:ℝ) ∈ Set.Ioi (0:ℝ) from hq)
      (show _ ∈ Set.Ioi (0:ℝ) from show (0:ℝ) < (n*exp (-c))^n * (n:ℝ)^(remainder c n / log n) by positivity)
    rw [log_mul (by positivity) (by positivity),log_pow,log_mul hn0.ne' (exp_pos _).ne',
      log_exp,log_rpow hn0,div_mul_cancel₀ _ hp.ne',remainder]
    ring

theorem main : ∃ c : ℝ, rate c ∧
    ∀ᶠ n : ℕ in atTop, ∃ β : ℝ, 1/2 ≤ β ∧ β ≤ exponent ∧
      (numQueens n : ℝ) = (n*exp (-c))^n * (n:ℝ)^β :=
  ⟨alpha,simkin_rate,formula simkin_rate⟩

end Timed
