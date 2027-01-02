module
public import DataT

@[expose] public section

/- Apache-2.0. Module adaptation for the Simkin bounds. See SOURCES.md for origins and changes. -/
/- Cancellation for every fixed complete board and time.
The sum-diagonal estimate is pointwise in the clocks, whereas the
difference-diagonal estimate is linear after taking the clock average. -/
open Real Finset QueensEntropy SimkinDynamic
open scoped BigOperators Classical
noncomputable section
namespace Timed
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
private lemma fibers (g : E n → D n) (w : E n → ℝ) (v : D n → ℝ) :
    (∑ e, w e * v (g e)) =
      ∑ k, (∑ e, if g e = k then w e else 0) * v k := by
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm (f := fun k e => if g e = k then w e * v k else 0)]
  simp

omit [NeZero n] in
private lemma occupied (U : Board n) (g : E n → D n)
    (hi : Function.Injective (g ∘ pos U)) (v : D n → ℝ) :
    (∑ k, I U g k * v k) = ∑ i, v (g (pos U i)) := by
  have C : univ.image (g ∘ pos U) = univ.filter (fun k => ∃ i, g (pos U i) = k) := by
    ext k
    simp
  change _ = ∑ i, v ((g ∘ pos U) i)
  rw [← sum_image (f:=v) hi.injOn,C,sum_filter]
  apply sum_congr rfl
  intro k _
  unfold I
  split <;> simp

variable (d : Data n) (U : Board n) (t : Fin n) (τ : Times n)

omit [NeZero n] in
private lemma groupR :
    (∑ e, rmain d U t τ e) =
      ∑ k, G d U t k * T d U t τ k * B d U t τ k := by
  have H := fibers S (part d U t τ) (fun k => G d U t k * T d U t τ k)
  simp only [B, rmain]
  convert H using 1
  · apply sum_congr rfl
    intro e _
    ring
  · apply sum_congr rfl
    intro k _
    ring

omit [NeZero n] in
private lemma sumB :
    (∑ k, B d U t τ k) = ∑ e, part d U t τ e := by
  unfold B
  rw [sum_comm]
  simp

private lemma averageB :
    (𝔼 τ : Times n, ∑ k, B d U t τ k) =
      ∑ k, d.p k * frac (d.p k) (time t) (I U M k) := by
  simp only [sumB,expect_sum_comm,part,← mul_expect,iavg]
  have H := fibers M d.q (fun k => frac (d.p k) (time t) (I U M k))
  simp only [d.minus] at H
  rw [← H]
  apply sum_congr rfl
  intro e _
  unfold frac l
  ring

private lemma minus_avg :
    (𝔼 τ : Times n, ∑ k, B d U t τ k) =
      (n:ℝ) - (∑ i, log (l d t (M (pos U i)))) -
        (∑ k, F (d.p k) (I U M k) (time t)) := by
  rw [averageB, ← occupied U M (minus_inj U) (fun k => log (l d t k)),
      ← d.total,← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  rw [F_alt _ _ _ (lp d t k)]
  unfold frac l
  ring

private lemma plus_each :
    (∑ e, rmain d U t τ e) ≤
      (∑ k, B d U t τ k) + (∑ i, log (T d U t τ (S (pos U i)))) -
        (∑ i, log (l d t (S (pos U i)))) -
        (∑ k, F (d.p k) (I U S k) (time t)) := by
  have hi (k : D n) (_ : k ∈ univ) : 0 ≤ I U S k ∧ I U S k ≤ 1 := by
    rcases bin U S k with h|h <;> rw [h] <;> norm_num
  have H := correction_sum univ d.p (I U S) (B d U t τ) (time0 t) (time1 t)
    (fun k _ => pp d k) hi (fun k _ => bn d U t τ k)
  rw [occupied U S (plus_inj U),sum_sub_distrib] at H
  simp only [sub_mul,one_mul,sum_sub_distrib] at H
  rw [groupR]
  unfold G T l
  linarith only [H]

private lemma main_each :
    (∑ e, rmain d U t τ e) - (∑ i, lmain d U t τ i) ≤
      (∑ k, B d U t τ k) - cost d U + (n:ℝ)*(log n + 2*log (u t)) +
        (∑ i, log (l d t (M (pos U i)))) -
        (∑ k, F (d.p k) (I U S k) (time t)) := by
  simp only [lmain,cost,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  linarith only [plus_each d U t τ]

lemma cancel :
    ((𝔼 τ : Times n, ∑ e, rmain d U t τ e) + d.a/(u t*d.c^3) -
      (𝔼 τ : Times n, ∑ i, lmain d U t τ i) + d.a/d.c^2) / (n:ℝ) ≤ stage d U t := by
  have H := expect_le_expect (s:=univ) (fun τ _ => main_each d U t τ)
  simp only [expect_sub_distrib,expect_add_distrib,Fintype.expect_const] at H
  rw [minus_avg] at H
  unfold stage
  apply div_le_div_of_nonneg_right _ (np n).le
  linarith only [H]

end Timed
