module
public import Entropy

@[expose] public section

/- Apache-2.0. Module adaptation for the Simkin bounds. See SOURCES.md for origins and changes. -/
/- Adaptive version of sequential coding from @bigdegenenergy R3.H1. -/
open Real Finset QueensEntropy
open scoped BigOperators
namespace Timed
noncomputable section
variable {Ω I : Type} [LinearOrder I]
theorem akraft (A B : I → Ω → Prop) [∀ i x, Decidable (A i x)]
    [∀ i x, Decidable (B i x)] (z : I → Ω → ℝ) (hz : ∀ i x, 0 < z i x)
    (hb : ∀ i x, B i x → A i x) (s : Finset I) (t : Finset Ω)
    (hw : ∀ i ∈ s, ∀ x ∈ t, ∀ y ∈ t, (∀ j ∈ s, j < i → (B j x ↔ B j y)) → z i x = z i y)
    (ha : ∀ i ∈ s, ∀ x ∈ t, ∀ y ∈ t, (∀ j ∈ s, j < i → (B j x ↔ B j y)) → (A i x ↔ A i y))
    (hin : ∀ x ∈ t, ∀ y ∈ t, (∀ i ∈ s, B i x ↔ B i y) → x = y) :
    ∑ x ∈ t, exp (-(∑ i ∈ s, charge (A i x) (B i x) (z i x))) ≤ 1 := by
  classical
  induction s using Finset.induction_on_min generalizing t with
  | empty =>
    have h : t.card ≤ 1 := Finset.card_le_one.mpr (fun x hx y hy => hin x hx y hy (by simp))
    simpa using (show (t.card : ℝ) ≤ 1 by exact_mod_cast h)
  | @insert i s hi ih =>
    have hni : i ∉ s := fun h => (hi i h).false
    rcases t.eq_empty_or_nonempty with rfl | ⟨u,hu⟩
    · simp
    let f x := exp (-(∑ j ∈ s, charge (A j x) (B j x) (z j x)))
    have hsub (v : Finset Ω) (hv : v ⊆ t) (h : ∀ x ∈ v, ∀ y ∈ v, B i x ↔ B i y) :
        ∑ x ∈ v, f x ≤ 1 := by
      apply ih v
      · intro j hj x hx y hy hxy
        apply hw j (mem_insert_of_mem hj) x (hv hx) y (hv hy)
        intro k hk hk'
        rcases mem_insert.mp hk with rfl | hk
        · exact h x hx y hy
        exact hxy k hk hk'
      · intro j hj x hx y hy hxy
        apply ha j (mem_insert_of_mem hj) x (hv hx) y (hv hy)
        intro k hk hk'
        rcases mem_insert.mp hk with rfl | hk
        · exact h x hx y hy
        exact hxy k hk hk'
      · intro x hx y hy hxy
        apply hin x (hv hx) y (hv hy)
        intro k hk
        rcases mem_insert.mp hk with rfl | hk
        · exact h x hx y hy
        exact hxy k hk
    have hA (x) (hx : x ∈ t) : A i x ↔ A i u := by
      apply ha i (mem_insert_self ..) x hx u hu
      intro j hj hji
      rcases mem_insert.mp hj with rfl | hj
      · exact (lt_irrefl _ hji).elim
      exact (hi j hj).not_gt.elim hji
    have hw' (x) (hx : x ∈ t) : z i x = z i u := by
      apply hw i (mem_insert_self ..) x hx u hu
      intro j hj hji
      rcases mem_insert.mp hj with rfl | hj
      · exact (lt_irrefl _ hji).elim
      exact (hi j hj).not_gt.elim hji
    by_cases h : A i u
    · rw [← sum_filter_add_sum_filter_not t (B i)]
      have h₁ := hsub (t.filter (B i)) (filter_subset ..) (by simp_all only [mem_filter]; tauto)
      have h₀ := hsub (t.filter (fun x => ¬ B i x)) (filter_subset ..) (by simp_all only [mem_filter]; tauto)
      calc
        _ = exp (-z i u) * z i u * (∑ x ∈ t.filter (B i), f x) +
            exp (-z i u) * ∑ x ∈ t.filter (fun x => ¬ B i x), f x := by
          simp only [mul_sum]
          congr 1 <;> apply sum_congr rfl <;> intro x hx <;> obtain ⟨hx,hb'⟩ := mem_filter.mp hx <;>
            simp [sum_insert hni, charge, hw' x hx, (hA x hx).mpr h, hb', sub_eq_add_neg,
              exp_add, exp_log (hz i u), f, mul_assoc, mul_comm]
        _ ≤ exp (-z i u) * z i u * 1 + exp (-z i u) * 1 := by
          exact add_le_add (mul_le_mul_of_nonneg_left h₁ (mul_nonneg (exp_pos _).le (hz i u).le))
            (mul_le_mul_of_nonneg_left h₀ (exp_pos _).le)
        _ ≤ 1 := by
          rw [exp_neg]
          have := exp_pos (z i u)
          field_simp
          linarith [add_one_le_exp (z i u)]
    · have hn (x) (hx : x ∈ t) : ¬ B i x := fun b => h ((hA x hx).mp (hb i x b))
      refine le_trans (le_of_eq (sum_congr rfl ?_)) (hsub t (Subset.refl _) ?_)
      · intro x hx
        simp [sum_insert hni, charge, hn x hx, (hA x hx).not.mpr h, f]
      · intro x hx y hy
        simp [hn x hx, hn y hy]

theorem aentropy [Fintype Ω] [Nonempty Ω] [Fintype I]
    (A B : I → Ω → Prop) [∀ i x, Decidable (A i x)] [∀ i x, Decidable (B i x)]
    (z : I → Ω → ℝ) (hz : ∀ i x, 0 < z i x) (hb : ∀ i x, B i x → A i x)
    (hw : ∀ i x y, (∀ j, j < i → (B j x ↔ B j y)) → z i x = z i y)
    (ha : ∀ i x y, (∀ j, j < i → (B j x ↔ B j y)) → (A i x ↔ A i y))
    (hin : ∀ x y, (∀ i, B i x ↔ B i y) → x = y) :
    log (Fintype.card Ω) ≤ ∑ i, 𝔼 x, charge (A i x) (B i x) (z i x) := by
  have h := akraft A B z hz hb univ univ
    (fun i _ x _ y _ h => hw i x y (fun j => h j (mem_univ _)))
    (fun i _ x _ y _ h => ha i x y (fun j => h j (mem_univ _)))
    (fun x _ y _ h => hin x y (fun i => h i (mem_univ _)))
  let N := (Fintype.card Ω : ℝ)
  have hp : 0 < N := by unfold N; positivity
  let f x := ∑ i, charge (A i x) (B i x) (z i x)
  have he (x : Ω) : log N + 1 - f x ≤ N * exp (-f x) := by
    have hh := add_one_le_exp (log N + -f x)
    rw [exp_add, exp_log hp] at hh
    linarith
  have hs := sum_le_sum (s := univ) (fun x _ => he x)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, ← mul_sum] at hs
  rw [← expect_sum_comm, Fintype.expect_eq_sum_div_card]
  apply (le_div_iff₀ hp).mpr
  change log N * N ≤ ∑ x, f x
  change N * _ - (∑ x, f x) ≤ N * ∑ x, exp (-f x) at hs
  change (∑ x, exp (-f x)) ≤ 1 at h
  linarith [mul_le_mul_of_nonneg_left h hp.le]


end
end Timed
