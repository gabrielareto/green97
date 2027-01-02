module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/- Apache-2.0. Module adaptation for the Simkin bounds. See SOURCES.md for origins and changes. -/
/-  Finite scalar core of the two-diagonal exposure argument.
    This file does not assume or prove any estimate on queens counts. -/
namespace SimkinDynamic
open Real Finset
noncomputable section

def ell (p t : ℝ) : ℝ := 1 - t*p
def weight (p t B : ℝ) : ℝ := 1/(ell p t + t*B)
def frac (p t I : ℝ) : ℝ := (1-t*I)/ell p t
def F (p I t : ℝ) : ℝ := -I * log (ell p t) + t*p*(I-p)/ell p t
def V (p I t : ℝ) : ℝ := t*p+(1-t*I)*log (ell p t)

lemma ell_pos {p t : ℝ} (hp : p < 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 < ell p t := by
  unfold ell
  nlinarith [mul_nonneg ht (sub_nonneg.mpr hp.le),
    mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hp.le)]

lemma correction_identity {p t I B : ℝ} (hl : 0 < ell p t)
    (hw : 0 < ell p t + t*B) :
    I*log (weight p t B) - (frac p t I * weight p t B - 1)*B - t*p*(I-p)/ell p t =
    I*(log (weight p t B) - t*(p-B)) +
      frac p t I * t * ell p t * (p-B)^2 * weight p t B := by
  unfold frac weight
  field_simp
  unfold ell
  ring

theorem correction {p t I B : ℝ} (hp : p < 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hi : 0 ≤ I) (hi' : I ≤ 1) (hb : 0 ≤ B) :
    t*p*(I-p)/ell p t ≤
      I*log (weight p t B) - (frac p t I * weight p t B - 1)*B := by
  have hl := ell_pos hp ht ht'
  have hw : 0 < ell p t + t*B := by positivity
  have hw' : 0 < weight p t B := by unfold weight; positivity
  have hu : 0 ≤ frac p t I := div_nonneg
    (sub_nonneg.mpr (mul_le_one₀ ht' hi hi')) hl.le
  have hlog : 0 ≤ log (weight p t B) - t*(p-B) := by
    have H := Real.log_le_sub_one_of_pos hw
    unfold weight
    rw [one_div, Real.log_inv]
    unfold ell at *
    linarith
  rw [← sub_nonneg, correction_identity hl hw]
  exact add_nonneg (mul_nonneg hi hlog) (by positivity)

lemma F_alt (p I t : ℝ) (hl : 0 < ell p t) :
    F p I t = p - I * log (ell p t) - (1-t*I)*p/ell p t := by
  unfold F
  field_simp
  unfold ell
  ring

lemma secant {p I t r : ℝ} (hp : p < 1) (hi : I ≤ 1)
    (ht : 0 ≤ t) (htr : t ≤ r) (hr : r ≤ 1) :
    V p I r - V p I t ≤ (r-t) * (p - I*log (ell p r) - (1-t*I)*p/ell p t) := by
  have ht0 := ell_pos hp ht (htr.trans hr)
  have hr0 := ell_pos hp (ht.trans htr) hr
  have hm : 0 ≤ 1-t*I := by
    nlinarith [mul_nonneg ht (sub_nonneg.mpr hi)]
  have h := Real.log_le_sub_one_of_pos (div_pos hr0 ht0)
  rw [Real.log_div hr0.ne' ht0.ne', show ell p r / ell p t - 1 =
    -((r-t)*p/ell p t) by field_simp; unfold ell; ring] at h
  unfold V
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [mul_le_mul_of_nonneg_left h hm]

lemma binary_step {p I t r : ℝ} (hp0 : 0 ≤ p) (hp : p < 1)
    (hi : I = 0 ∨ I = 1) (ht : 0 ≤ t) (htr : t ≤ r) (hr : r ≤ 1) :
    V p I r - V p I t ≤ (r-t) * (F p I t + I*(F p I r - F p I t)) := by
  have ht0 := ell_pos hp ht (htr.trans hr)
  have hr0 := ell_pos hp (ht.trans htr) hr
  have hi' : I ≤ 1 := by rcases hi with h|h <;> linarith
  refine (secant hp hi' ht htr hr).trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr htr))
  rcases hi with rfl|rfl
  · rw [F_alt p 0 t ht0]
    simp
  · have h : (1-r*1)*p/ell p r ≤ (1-t*1)*p/ell p t := by
      rw [div_le_div_iff₀ hr0 ht0]
      unfold ell
      linarith only [mul_nonneg (mul_nonneg hp0 (sub_nonneg.mpr htr)) (sub_nonneg.mpr hp.le)]
    rw [F_alt p 1 r hr0]
    linarith only [h]

theorem grid_bound {p I : ℝ} (hp0 : 0 ≤ p) (hp : p < 1)
    (hi : I = 0 ∨ I = 1) {n : ℕ} (hn : 0 < n) :
    p + (1-I)*log (1-p) - I*(p-log (1-p))/(n:ℝ) ≤
    (∑ k ∈ range n, F p I ((k:ℝ)/n)) / (n:ℝ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let f (k : ℕ) := F p I ((k:ℝ)/n)
  let v (k : ℕ) := V p I ((k:ℝ)/n)
  have hyp : ∀ k ∈ range n, v (k+1) - v k ≤
      (f k + I*(f (k+1) - f k)) / (n:ℝ) := by
    intro k hk
    have hk' : (k:ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hk)
    have h := binary_step hp0 hp hi (show 0 ≤ (k:ℝ)/n by positivity)
      (show (k:ℝ)/n ≤ ((k:ℝ)+1)/n from
        div_le_div_of_nonneg_right (by linarith) hn'.le)
      ((div_le_iff₀ hn').mpr (by simpa using hk'))
    rw [← sub_div, add_sub_cancel_left, one_div, inv_mul_eq_div] at h
    simpa only [v,f,Nat.cast_add,Nat.cast_one] using h
  have s := Finset.sum_le_sum hyp
  rw [sum_range_sub] at s
  simp only [div_eq_mul_inv] at s
  rw [← sum_mul, sum_add_distrib, ← mul_sum, sum_range_sub, ← div_eq_mul_inv] at s
  have hv : v n - v 0 = p + (1-I)*log (1-p) := by
    simp [v, V, ell, div_self hn'.ne']
  have hf : I*(f n - f 0) = I*(p-log (1-p)) := by
    unfold f
    rw [div_self hn'.ne', Nat.cast_zero, zero_div, F_alt p I 1 (ell_pos hp (by norm_num) le_rfl)]
    rcases hi with rfl|rfl <;> simp [F,ell]
  rw [hv,hf,add_div] at s
  exact sub_le_iff_le_add.mpr s

/-- A one-sided change bound. Applying it in both directions gives (2). -/
theorem perturbation {p t B B' c ε : ℝ} (hc : 0 < c) (hl : c ≤ ell p t)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hb : 0 ≤ B) (hb' : 0 ≤ B') (he : 0 ≤ ε)
    (hd : B - B' ≤ ε) :
    weight p t B' ≤ (1+ε/c) * weight p t B ∧
    log (weight p t B') - log (weight p t B) ≤ ε/c := by
  have he0 := hc.trans_le hl
  have h := show 0 < ell p t + t*B by positivity
  have h' := show 0 < ell p t + t*B' by positivity
  have h1 : 0 < weight p t B := by unfold weight; positivity
  have h2 : 0 < weight p t B' := by unfold weight; positivity
  have h3 : weight p t B' / weight p t B ≤ 1+ε/c := by
    have H : t*(B-B') ≤ ε :=
      (mul_le_mul_of_nonneg_left hd ht).trans (mul_le_of_le_one_left he ht')
    have H' : c ≤ ell p t + t*B' := hl.trans (le_add_of_nonneg_right (by positivity))
    unfold weight
    field_simp
    linarith only [mul_le_mul_of_nonneg_left H hc.le, mul_le_mul_of_nonneg_left H' he]
  refine ⟨(div_le_iff₀ h1).mp h3, ?_⟩
  rw [← Real.log_div h2.ne' h1.ne']
  linarith only [Real.log_le_sub_one_of_pos (div_pos h2 h1), h3]

/-- Pointwise cancellation grouped by the two diagonal families.
    The second orientation uses the deterministic choice B=p. -/
theorem correction_sum {D : Type*} (lines : Finset D) (p I B : D → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hp : ∀ v ∈ lines, p v < 1)
    (hi : ∀ v ∈ lines, 0 ≤ I v ∧ I v ≤ 1) (hb : ∀ v ∈ lines, 0 ≤ B v) :
    ∑ v ∈ lines, F (p v) (I v) t ≤
      (∑ v ∈ lines, I v * (log (weight (p v) t (B v)) - log (ell (p v) t))) -
      ∑ v ∈ lines, (frac (p v) t (I v) * weight (p v) t (B v) - 1)*B v := by
  rw [← sum_sub_distrib]
  apply Finset.sum_le_sum
  intro v hv
  unfold F
  linarith only [correction (hp v hv) ht ht' (hi v hv).1 (hi v hv).2 (hb v hv)]

end
end SimkinDynamic
