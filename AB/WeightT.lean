module
public import DataT
public import Clock

@[expose] public section

/- Apache-2.0. Module adaptation for the Simkin bounds. See SOURCES.md for origins and changes. -/
open Real Finset QueensEntropy SimkinDynamic
open scoped BigOperators Classical
noncomputable section
namespace Timed
variable {n : ℕ} [NeZero n]
set_option linter.unusedSectionVars false
variable (d : Data n) (U : Board n) (t : Fin n)

lemma idle_mono (τ : Times n) (j : Fin n) (k : D n) {x y : Fin n} (h : x ≤ y) :
    idle U t (Function.update τ j x) k ≤ idle U t (Function.update τ j y) k := by
  have H (i : Fin n) : Function.update τ j x i ≤ Function.update τ j y i := by
    by_cases hi : i = j <;> simp [hi,h]
  unfold idle bit
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact (h2 (fun i hi => (h1 i hi).trans (H i))).elim
  · norm_num
  · exact le_rfl

lemma tmono (k : D n) (j : Fin n) (τ : Times n) :
    Antitone (fun x : Fin n => T d U t (Function.update τ j x) k) := by
  intro x y h
  apply one_div_le_one_div_of_le
  · exact add_pos_of_pos_of_nonneg (lp d t k) (mul_nonneg (time0 t) (bn d U t _ k))
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (time0 t)
  apply sum_le_sum
  intro e _
  split
  · exact mul_le_mul_of_nonneg_left (idle_mono U t τ j _ h) (div_pos (d.qp e) (lp d t _)).le
  · exact le_rfl

lemma changed (τ : Times n) (j : Fin n) :
    B d U t (Function.update τ j t) (S (pos U j)) - B d U t τ (S (pos U j)) ≤
      d.a / n / d.c := by
  unfold B
  rw [← sum_sub_distrib, sum_eq_single (pos U j)]
  · simp only [if_true,part]
    have ep := d.qp (pos U j)
    have el := lp d t (M (pos U j))
    have ev := (div_le_div_of_nonneg_left ep.le d.hc (lmin d t (M (pos U j)))).trans
      (div_le_div_of_nonneg_right (d.cap _) d.hc.le)
    unfold idle bit
    split_ifs <;> linarith [div_pos ep el]
  · intro e _ he
    split
    next h =>
      have hM : M (pos U j) ≠ M e := by
        intro hm
        have h1 : e.1.val + e.2.val = j.val + (U.val j).val := congrArg Fin.val h
        have h2 := congrArg Fin.val hm
        simp only [M,minus,plus,pos,Fin.val_rev] at h2
        exact he (Prod.ext (Fin.ext (by simp only [pos]; omega)) (Fin.ext (by simp only [pos]; omega)))
      have eq : idle U t (Function.update τ j t) (M e) = idle U t τ (M e) := by
        have hh : (∀ i ∈ hits U M (M e), t ≤ Function.update τ j t i) ↔
            ∀ i ∈ hits U M (M e), t ≤ τ i := by
          apply forall_congr'
          intro i
          apply forall_congr'
          intro hi
          have ne : i ≠ j := by rintro rfl; exact hM (mem_filter.mp hi).2
          rw [Function.update_of_ne ne]
        simp only [idle,bit,hh]
      rw [part,part,eq,sub_self]
    next => simp
  · simp

lemma zlog (τ : Times n) (i : Fin n) :
    log (z d U t τ (pos U i)) = lmain d U t τ i := by
  unfold z lmain
  have N := np n
  have ut := u_pos t
  have h := lp d t (S (pos U i))
  have g := lp d t (M (pos U i))
  have hp := d.qp (pos U i)
  rw [Real.log_mul (by positivity) (tp d U t τ _).ne',Real.log_div (d.qp _).ne' (by positivity), Real.log_mul (by positivity) g.ne',
      Real.log_mul (by positivity) h.ne',Real.log_mul N.ne' (by positivity),log_pow]
  push_cast
  ring

lemma log_lower (i : Fin n) :
    ((𝔼 τ : Times n, lmain d U t τ i) - d.a / n / d.c / d.c) / (n:ℝ) ≤
      𝔼 τ : Times n, bit (τ i = t) * log (z d U t τ (pos U i)) := by
  simp only [zlog]
  apply Clock.time_lower
  intro τ
  have g := (perturbation d.hc (lmin d t (S (pos U i))) (time0 t) (time1 t)
    (bn d U t (Function.update τ i t) _) (bn d U t τ _) (by have := d.ha; have := d.hc; positivity)
    (changed d U t τ i)).2
  unfold lmain T
  linarith only [g]
end Timed
