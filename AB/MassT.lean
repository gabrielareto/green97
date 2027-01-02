module
public import WeightT

@[expose] public section

/- Apache-2.0. Module adaptation for the Simkin bounds. See SOURCES.md for origins and changes. -/
open Real Finset QueensEntropy SimkinDynamic
open scoped BigOperators Classical
noncomputable section
namespace Timed
variable {n : ℕ} [NeZero n]
set_option linter.unusedSectionVars false
variable (d : Data n) (U : Board n) (t : Fin n)

def activeZ (τ : Times n) (e : E n) :=
  if free pos forb (toLex (t,e)) (U,τ) then z d U t τ e else 0
lemma remote (e : E n) (ne : e ≠ pos U e.1) :
    (n:ℝ) * (𝔼 τ : Times n, activeZ d U t τ e) ≤ 𝔼 τ : Times n, rmain d U t τ e := by
  let f (τ : Times n) := T d U t τ (S e)
  have hc := off U e ne t
  have H := Clock.free_extra_le t (A U e) (hits U M (M e)) f hc.1
    (fun j _ τ => tmono d U t (S e) j τ) (fun τ => (tp d U t τ _).le)
  have H' : (𝔼 τ : Times n, bit (∀ j ∈ A U e ∪ hits U M (M e), t ≤ τ j) * f τ) ≤
      u t ^ (A U e).card * (𝔼 τ : Times n, idle U t τ (M e) * f τ) := by
    convert H using 1
    · apply expect_congr rfl
      intro τ _
      unfold bit
      split_ifs <;> rfl
    · congr 1
      apply expect_congr rfl
      intro τ _
      unfold idle bit
      split_ifs <;> rfl
  let c := d.q e / ((n:ℝ) * (u t)^2 * l d t (S e) * l d t (M e))
  have cp : 0 < c := div_pos (d.qp e) (mul_pos (mul_pos (mul_pos (np n) (pow_pos (u_pos t) 2))
    (lp d t _)) (lp d t _))
  have a1 (τ : Times n) : activeZ d U t τ e =
      c * (bit (∀ j ∈ A U e ∪ hits U M (M e), t ≤ τ j) * f τ) := by
    by_cases h : free pos forb (toLex (t,e)) (U,τ)
    · rw [activeZ,if_pos h,bit,if_pos ((blockers_eq U e t τ).mp h),one_mul]; rfl
    · rw [activeZ,if_neg h,bit,if_neg (mt (blockers_eq U e t τ).mpr h),zero_mul,mul_zero]
  simp only [a1,← mul_expect]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H' cp.le) (np n).le).trans
  rw [hc.2, mul_expect,mul_expect,mul_expect]
  apply expect_le_expect
  intro τ _
  have N := np n
  have hu := u_pos t
  have h1 := lp d t (S e)
  have h2 := lp d t (M e)
  change _ * (_ * (_ * (idle U t τ (M e) * f τ))) ≤ _
  unfold rmain G frac part c f
  change _ ≤ (1-time t*I U S (S e))/l d t (S e) * _ * _
  exact le_of_eq (by field_simp)

lemma localZ (i : Fin n) :
    (n:ℝ) * (𝔼 τ : Times n, activeZ d U t τ (pos U i)) ≤
      d.a / (u t * d.c^3) / n := by
  let e := pos U i
  have N := np n
  have hc := d.hc
  have hu := u_pos t
  have ha := d.ha
  let C := (d.a / n) / ((n:ℝ)*u t^2*d.c*d.c) * (1/d.c)
  have h (τ : Times n) : activeZ d U t τ e ≤ bit (t ≤ τ i) * C := by
    unfold activeZ
    split
    next h =>
      have hi : t ≤ τ i := h i (Or.inl rfl)
      rw [bit,if_pos hi,one_mul]
      have hT : T d U t τ (S e) ≤ 1/d.c := by
        apply one_div_le_one_div_of_le hc
        exact (lmin d t (S e)).trans (le_add_of_nonneg_right (mul_nonneg (time0 t) (bn d U t τ _)))
      have hp := lp d t (S e)
      have hq := lp d t (M e)
      have he := d.qp e
      unfold z C
      have ht := tp d U t τ (S e)
      gcongr
      all_goals first | apply Data.cap | apply lmin
    next => unfold bit C; split <;> positivity
  have he := expect_le_expect (s:=univ) (fun τ _ => h τ)
  rw [← expect_mul] at he
  have hi := available_prob t (fun j : Fin n => j = i)
  simp only [forall_eq,filter_eq',mem_univ,if_true,card_singleton,pow_one] at hi
  rw [hi] at he
  apply (mul_le_mul_of_nonneg_left he N.le).trans
  unfold C
  apply le_of_eq
  field_simp


lemma rnonneg (τ : Times n) (e : E n) : 0 ≤ rmain d U t τ e := by
  have h : 0 ≤ 1 - time t * I U S (S e) := by
    rcases bin U S (S e) with h|h <;> rw [h] <;> linarith [time1 t]
  have hi : 0 ≤ idle U t τ (M e) := by unfold idle bit; split <;> norm_num
  exact mul_nonneg (mul_nonneg (div_nonneg h (lp d t _).le)
    (mul_nonneg (div_pos (d.qp _) (lp d t _)).le hi)) (tp d U t τ _).le

lemma mass : (n:ℝ) * (𝔼 τ : Times n, ∑ e, activeZ d U t τ e) ≤
    (𝔼 τ : Times n, ∑ e, rmain d U t τ e) + d.a/(u t*d.c^3) := by
  let f (e : E n) := if U.val e.1 = e.2 then d.a / (u t*d.c^3) / n else 0
  have N := np n
  have hf : (∑ e, f e) = d.a/(u t*d.c^3) := by
    rw [Fintype.sum_prod_type]
    simp [f]; field_simp
  rw [expect_sum_comm,expect_sum_comm,mul_sum,← hf,← sum_add_distrib]
  apply sum_le_sum
  intro e _
  by_cases h : U.val e.1 = e.2
  · have eq : pos U e.1 = e := Prod.ext rfl h
    have hh := localZ d U t e.1
    rw [eq] at hh
    apply hh.trans
    have hn : 0 ≤ 𝔼 τ : Times n, rmain d U t τ e := expect_nonneg fun τ _ => rnonneg d U t τ e
    simpa [f,h] using (le_add_of_nonneg_left hn : d.a / (u t*d.c^3) / n ≤ _)
  · simp only [f,if_neg h,add_zero]
    exact remote d U t e fun eq => h (congrArg Prod.snd eq.symm)
end Timed
