module
public import Dynamic
public import Entropy

@[expose] public section

/- Apache-2.0. Module adaptation for the Simkin bounds. See SOURCES.md for origins and changes. -/
/- Independent clocks. Finite summation of the stage bounds, not a proof of
   their hypotheses. The two orientations each have 2n potential labels. -/
namespace Timed
open QueensEntropy SimkinDynamic Real Finset
noncomputable section

def K (a c : ℝ) : ℝ := 4*(1-log c)+4+2*a/c^3+a/c^2

private lemma log_step (x : ℝ) (hx : 0 < x) :
    1/(x+1) ≤ log (x+1)-log x := by
  have H := Real.log_le_sub_one_of_pos (show 0 < x/(x+1) by positivity)
  have e : x/(x+1) - 1 = -(1/(x+1)) := by field_simp; ring
  rw [Real.log_div hx.ne' (by positivity),e] at H
  linarith

private lemma two_sums (m : ℕ) (hm : 0 < m) :
    (∑ i ∈ range m, 1/((i:ℝ)+1)) ≤ 1 + log m ∧
    (∑ i ∈ range m, log ((i:ℝ)+1)) ≤ (m:ℝ)*log m - m + 1 + log m := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst k; norm_num
    have hk0 : 0 < k := Nat.pos_of_ne_zero hk
    have hx : 0 < (k:ℝ) := by exact_mod_cast hk0
    obtain ⟨ih₁,ih₂⟩ := ih hk0
    have st := log_step k hx
    have st' := (div_le_iff₀ (by positivity : 0 < (k:ℝ)+1)).mp st
    rw [sum_range_succ, sum_range_succ, Nat.cast_succ]
    constructor
    · linarith
    · linarith

private lemma one_le_log_n {n : ℕ} (hn : 4 ≤ n) : 1 ≤ log (n:ℝ) := by
  have h := log_step 1 (by norm_num)
  norm_num at h
  have he : log (4:ℝ) = log 2 + log 2 := by
    rw [← Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
    norm_num
  have hu : (4:ℝ) ≤ n := by exact_mod_cast hn
  linarith [Real.log_le_log (by norm_num : (0:ℝ) < 4) hu]

variable {n : ℕ} [NeZero n]

lemma clock_log_sum :
    (∑ t : Fin n, log (u t)) ≤ -(n:ℝ) + 1 + log n := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  have hu (i : Fin n) : log (u i.rev) = log ((i.val:ℝ)+1) - log n := by
    have he : n - i.rev.val = i.val + 1 := by rw [Fin.val_rev]; omega
    rw [u,he,Nat.cast_add,Nat.cast_one,log_div (by positivity) hnr.ne']
  rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin n => log (u i))]
  simp only [Fin.revPerm_apply,hu,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => log ((i:ℝ)+1))]
  linarith only [(two_sums n hn).2]

lemma clock_loss_sum (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    (∑ t : Fin n, a/(u t*c^3)) / (n:ℝ) ≤ (a/c^3)*(1+log n) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  have hu (i : Fin n) : a/(u i.rev*c^3)/(n:ℝ) = (a/c^3)*(1/((i.val:ℝ)+1)) := by
    have he : n - i.rev.val = i.val + 1 := by rw [Fin.val_rev]; omega
    rw [u,he,Nat.cast_add,Nat.cast_one]
    field_simp
  rw [sum_div,← Equiv.sum_comp Fin.revPerm (fun i : Fin n => a/(u i*c^3)/(n:ℝ))]
  simp only [Fin.revPerm_apply,hu,← mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => 1/((i:ℝ)+1))]
  exact mul_le_mul_of_nonneg_left (two_sums n hn).1 (by positivity)

lemma family_grid (p I : D n → ℝ) (c : ℝ)
    (hc : 0 < c) (hc1 : c ≤ 1) (hp : ∀ k, 0 ≤ p k) (hpc : ∀ k, p k ≤ 1-c)
    (hm : ∑ k, p k = (n:ℝ)) (hi : ∀ k, I k = 0 ∨ I k = 1) :
    (n:ℝ) + (∑ k, (1-I k)*log (1-p k)) - 2*(1-log c) ≤
      (∑ t : Fin n, ∑ k, F (p k) (I k) ((t.val:ℝ)/n)) / (n:ℝ) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  have step (k : D n) : p k + (1-I k)*log (1-p k) - (1-log c)/(n:ℝ) ≤
      (∑ t : Fin n, F (p k) (I k) ((t.val:ℝ)/n)) / (n:ℝ) := by
    have hck : c ≤ 1-p k := by linarith only [hpc k]
    have hck' : p k < 1 := by linarith
    rw [Fin.sum_univ_eq_sum_range (fun i => F (p k) (I k) ((i:ℝ)/n))]
    refine le_trans (sub_le_sub_left (div_le_div_of_nonneg_right ?_ hnr.le) _)
      (grid_bound (hp k) hck' (hi k) hn)
    rcases hi k with he|he
    · rw [he,zero_mul]
      linarith [Real.log_nonpos hc.le hc1]
    · rw [he,one_mul]
      linarith [Real.log_le_log hc hck]
  have H := sum_le_sum (s := univ) (fun k _ => step k)
  rw [sum_sub_distrib,sum_add_distrib,hm,sum_const,nsmul_eq_mul,card_univ, ← sum_div, sum_comm
    (s := univ) (t := (univ : Finset (Fin n)))] at H
  have conf : (Fintype.card (D n):ℝ)*((1-log c)/(n:ℝ)) = 2*(1-log c) := by
    rw [show Fintype.card (D n) = 2*n from Fintype.card_fin _,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
  rwa [conf] at H

/-- For fixed uniform bounds a,c, the loss from the diagonal grid, factorial
    and harmonic sums is bounded by an explicit multiple of log n. -/
theorem sum_stage (p I J : D n → ℝ) (cost C a c L : ℝ)
    (hn : 4 ≤ n) (ha : 0 < a) (hc : 0 < c) (hc1 : c ≤ 1)
    (hp : ∀ k, 0 ≤ p k) (hpc : ∀ k, p k ≤ 1-c)
    (hm : ∑ k, p k = (n:ℝ)) (hi : ∀ k, I k = 0 ∨ I k = 1)
    (hj : ∀ k, J k = 0 ∨ J k = 1)
    (hcost : cost + (∑ k, (1-I k)*log (1-p k)) + (∑ k, (1-J k)*log (1-p k)) ≥
      -(n:ℝ)*(1-C) - 2*n - n*log n)
    (hs : L + n*log n ≤ ∑ t : Fin n,
      ((n:ℝ) + a/(u t*c^3) - cost + (n:ℝ)*(log n + 2*log (u t)) + a/c^2
       - (∑ k, F (p k) (I k) ((t.val:ℝ)/n))
       - (∑ k, F (p k) (J k) ((t.val:ℝ)/n))) / (n:ℝ)) :
    L ≤ n*(log n-C) + K a c * log n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hI := family_grid p I c hc hc1 hp hpc hm hi
  have hJ := family_grid p J c hc hc1 hp hpc hm hj
  have hl := clock_log_sum (n := n)
  have he := clock_loss_sum (n := n) a c ha hc
  rw [← sum_div] at hs
  simp only [sum_sub_distrib,sum_add_distrib, ← mul_sum,sum_const,nsmul_eq_mul,card_univ,
    Fintype.card_fin] at hs
  rw [sub_div, sub_div, add_div, add_div, sub_div, add_div, mul_div_cancel_left₀ _ hn'.ne',
    mul_div_cancel_left₀ _ hn'.ne', mul_div_cancel_left₀ _ hn'.ne',
    mul_div_cancel_left₀ _ hn'.ne'] at hs
  have hpartial : L ≤ n*(log n-C) + (4*(1-log c)+2+2*log n+
      (a/c^3)*(1+log n)+a/c^2) := by
    linarith only [hs,hI,hJ,hcost,hl,he]
  refine hpartial.trans (add_le_add_right ?_ _)
  have hnlog := one_le_log_n hn
  have hb : 0 ≤ 4*(1-log c)+2+a/c^3+a/c^2 := by
    have := Real.log_nonpos hc.le hc1
    have : 0 ≤ 1-log c := by linarith
    positivity
  unfold K
  rw [mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left hnlog hb]

end
end Timed
