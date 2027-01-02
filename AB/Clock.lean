module
public import Entropy

@[expose] public section

/- Apache-2.0. Module adaptation for the Simkin bounds. See SOURCES.md for origins and changes. -/
/- Anti-correlation against arbitrary free sets under independent finite clocks.
   Uses QueensEntropy.bit and u from Entropy.lean, with no board assumptions. -/
open Finset QueensEntropy
open scoped BigOperators
namespace Clock
noncomputable section

variable {J : Type} [Fintype J] [DecidableEq J] {L : ℕ} [NeZero L]

/-- Swap one clock with a fresh independent one. -/
theorem resample (j : J) (g : (J → Fin L) → ℝ) :
    (𝔼 τ, g τ) = 𝔼 τ : J → Fin L, 𝔼 x : Fin L, g (Function.update τ j x) := by
  let f (z : (J → Fin L) × Fin L) := (Function.update z.1 j z.2, z.1 j)
  have inv : Function.Involutive f := by
    intro z
    simp [f]
  let e : Equiv.Perm ((J → Fin L) × Fin L) := ⟨f, f, inv, inv⟩
  have h := Fintype.expect_equiv e (fun z => g (f z).1)
    (fun z => g z.1) (fun _ => rfl)
  rw [prod_avg,prod_avg] at h
  simpa only [f, Fintype.expect_const] using h.symm

omit [NeZero L] in
lemma tail (t : Fin L) : (𝔼 x : Fin L, bit (t ≤ x)) = u t := by
  rw [Fintype.expect_eq_sum_div_card]
  have eq : univ.filter (fun r : Fin L => t ≤ r) = Ici t := by ext; simp
  simp [bit, eq, Fin.card_Ici, u]

/-- One-coordinate rearrangement, with no sign assumption on the function. -/
lemma rearrange (t : Fin L) (g : Fin L → ℝ) (hg : Antitone g) :
    (𝔼 x, bit (t ≤ x) * g x) ≤ u t * (𝔼 x, g x) := by
  have H (x y : Fin L) :
      bit (t ≤ x) * g x + bit (t ≤ y) * g y ≤
        bit (t ≤ x) * g y + bit (t ≤ y) * g x := by
    by_cases hx : t ≤ x <;> by_cases hy : t ≤ y
    · simp [bit,hx,hy,add_comm]
    · simpa [bit,hx,hy] using hg ((lt_of_not_ge hy).le.trans hx)
    · simpa [bit,hx,hy] using hg ((lt_of_not_ge hx).le.trans hy)
    · simp [bit,hx,hy]
  have h := expect_le_expect (s := univ) (fun x _ =>
    expect_le_expect (s := univ) (fun y _ => H x y))
  simp only [expect_add_distrib, Fintype.expect_const, ← mul_expect,
    ← expect_mul, tail] at h
  linarith

theorem single_le (j : J) (t : Fin L) (T : (J → Fin L) → ℝ)
    (hm : ∀ τ : J → Fin L, Antitone (fun x : Fin L => T (Function.update τ j x))) :
    (𝔼 τ : J → Fin L, bit (t ≤ τ j) * T τ) ≤ u t * (𝔼 τ, T τ) := by
  rw [resample j (fun τ => bit (t ≤ τ j) * T τ), resample j T, mul_expect]
  apply expect_le_expect
  intro τ _
  simp only [Function.update_self]
  exact rearrange t _ (hm τ)

theorem time_eq (j : J) (t : Fin L) (g : (J → Fin L) → ℝ) :
    (𝔼 τ : J → Fin L, bit (τ j = t) * g τ) =
      (𝔼 τ : J → Fin L, g (Function.update τ j t)) / (L:ℝ) := by
  rw [resample j (fun τ => bit (τ j = t) * g τ), div_eq_mul_inv, expect_mul]
  apply expect_congr rfl
  intro τ _
  rw [Fintype.expect_eq_sum_div_card]
  simp [bit, ite_mul, div_eq_mul_inv]

theorem time_lower (j : J) (t : Fin L) (g : (J → Fin L) → ℝ) (ε : ℝ)
    (hg : ∀ τ : J → Fin L, g τ - ε ≤ g (Function.update τ j t)) :
    ((𝔼 τ, g τ) - ε) / (L:ℝ) ≤ (𝔼 τ : J → Fin L, bit (τ j = t) * g τ) := by
  rw [time_eq]
  have h := expect_le_expect (s := univ) (fun τ _ => hg τ)
  rw [expect_sub_distrib, Fintype.expect_const] at h
  exact div_le_div_of_nonneg_right h (by positivity)

omit [NeZero L] in
lemma mul_antitone (t : Fin L) (D : Finset J) (T : (J → Fin L) → ℝ)
    (j : J) (hj : j ∉ D)
    (hm : ∀ τ : J → Fin L, Antitone (fun x : Fin L => T (Function.update τ j x))) :
    ∀ τ : J → Fin L, Antitone (fun x : Fin L =>
      bit (∀ i ∈ D, t ≤ Function.update τ j x i) * T (Function.update τ j x)) := by
  intro τ x y hxy
  have eq (z : Fin L) : bit (∀ i ∈ D, t ≤ Function.update τ j z i) =
      bit (∀ i ∈ D, t ≤ τ i) := by
    have iff : (∀ i ∈ D, t ≤ Function.update τ j z i) ↔ (∀ i ∈ D, t ≤ τ i) :=
      forall_congr' fun i => forall_congr' fun hi => by
        have hn : i ≠ j := by rintro rfl; exact hj hi
        rw [Function.update_of_ne hn]
    simp only [bit,iff]
  dsimp only
  rw [eq x,eq y]
  exact mul_le_mul_of_nonneg_left (hm τ hxy) (by unfold bit; split <;> norm_num)

theorem free_le (t : Fin L) (A : Finset J) (T : (J → Fin L) → ℝ)
    (hm : ∀ j ∈ A, ∀ τ : J → Fin L, Antitone (fun x : Fin L => T (Function.update τ j x))) :
    (𝔼 τ : J → Fin L, bit (∀ j ∈ A, t ≤ τ j) * T τ) ≤ u t ^ A.card * (𝔼 τ, T τ) := by
  induction A using Finset.induction_on with
  | empty => simp [bit]
  | @insert j A hj ih =>
    let g (τ : J → Fin L) := bit (∀ i ∈ A, t ≤ τ i) * T τ
    have hh := single_le j t g (mul_antitone t A T j hj (hm j (mem_insert_self ..)))
    have eq (τ : J → Fin L) : bit (∀ i ∈ insert j A, t ≤ τ i) * T τ =
        bit (t ≤ τ j) * g τ := by
      by_cases h : t ≤ τ j <;> simp [bit,g,h]
    simp only [eq,card_insert_of_notMem hj,pow_succ',mul_assoc]
    exact hh.trans (mul_le_mul_of_nonneg_left
      (ih (fun i hi => hm i (mem_insert_of_mem hi))) (u_pos t).le)

theorem free_extra_le (t : Fin L) (A D : Finset J) (T : (J → Fin L) → ℝ)
    (hd : Disjoint A D)
    (hm : ∀ j ∈ A, ∀ τ : J → Fin L, Antitone (fun x : Fin L => T (Function.update τ j x)))
    (_hp : ∀ τ, 0 ≤ T τ) :
    (𝔼 τ : J → Fin L, bit (∀ j ∈ A ∪ D, t ≤ τ j) * T τ) ≤
      u t ^ A.card * (𝔼 τ : J → Fin L, bit (∀ j ∈ D, t ≤ τ j) * T τ) := by
  let g (τ : J → Fin L) := bit (∀ i ∈ D, t ≤ τ i) * T τ
  have eq (τ : J → Fin L) : bit (∀ j ∈ A ∪ D, t ≤ τ j) * T τ =
      bit (∀ j ∈ A, t ≤ τ j) * g τ := by
    have aux (P Q R : Prop) [Decidable P] [Decidable Q] [Decidable R] (he : R ↔ P ∧ Q) :
        bit R * T τ = bit P * (bit Q * T τ) := by
      by_cases hp : P <;> by_cases hq : Q <;> simp [bit,he,hp,hq]
    exact aux _ _ _ forall_mem_union
  simp only [eq]
  exact free_le t A g (fun j hj => mul_antitone t D T j (disjoint_left.mp hd hj) (hm j hj))

end
end Clock
