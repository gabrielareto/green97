module
public import Adaptive
public import Dynamic

@[expose] public section

/- Apache-2.0. Module adaptation for the Simkin bounds. See SOURCES.md for origins and changes. -/
open Real Finset QueensEntropy SimkinDynamic
open scoped BigOperators Classical
noncomputable section
namespace Timed
set_option linter.unusedSectionVars false
variable {n : ℕ} [NeZero n]

abbrev E (n : ℕ) := Fin n × Fin n
abbrev Times (n : ℕ) := Fin n → Fin n
abbrev Sol (n : ℕ) := Board n × Times n
def S (e : E n) := plus e.1 e.2
def M (e : E n) := minus e.1 e.2
def pos (U : Board n) (i : Fin n) : E n := (i,U.val i)
def time (t : Fin n) := (t.val:ℝ)/n
lemma time0 (t : Fin n) : 0 ≤ time t := by unfold time; positivity
lemma time1 (t : Fin n) : time t ≤ 1 := by
  unfold time
  apply div_le_one_of_le₀ _ (by positivity)
  exact_mod_cast t.isLt.le
lemma ueq (t : Fin n) : u t = 1 - time t := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [u,time,Nat.cast_sub t.isLt.le,sub_div,div_self hn.ne']
def hits (U : Board n) (g : E n → D n) (k : D n) :=
  univ.filter (fun i => g (pos U i) = k)
def I (U : Board n) (g : E n → D n) (k : D n) : ℝ :=
  if ∃ i, g (pos U i) = k then 1 else 0
lemma bin (U : Board n) (g : E n → D n) (k : D n) :
    I U g k = 0 ∨ I U g k = 1 := by unfold I; split <;> simp
lemma hcard (U : Board n) (g : E n → D n) (k : D n)
    (hi : Function.Injective (g ∘ pos U)) :
    ∀ t : Fin n, u t ^ (hits U g k).card = 1-time t*I U g k := by
  intro t
  unfold I
  split
  next h =>
    obtain ⟨i,hi'⟩ := h
    have h : hits U g k = {i} := by
      ext j
      simp only [hits,mem_filter,mem_univ,true_and,mem_singleton]
      exact ⟨fun hj => hi (hj.trans hi'.symm),fun hj => hj.symm ▸ hi'⟩
    simp [h,ueq]
  next h =>
    push Not at h
    simp [hits,h]
def idle (U : Board n) (t : Fin n) (τ : Times n) (k : D n) :=
  bit (∀ i ∈ hits U M k, t ≤ τ i)
lemma iavg (U : Board n) (t : Fin n) (k : D n) :
    (𝔼 τ : Times n, idle U t τ k) = 1 - time t * I U M k := by
  have hp := available_prob t (fun i => i ∈ hits U M k)
  simp only [filter_mem_eq_inter,univ_inter] at hp
  rw [hcard U M k (minus_inj U) t] at hp
  convert hp using 1
  apply expect_congr rfl
  intro τ _
  unfold idle bit
  split_ifs <;> rfl
def forb (e f : E n) : Prop :=
  e.1 = f.1 ∨ e.2 = f.2 ∨ S e = S f ∨ M e = M f
def A (U : Board n) (e : E n) :=
  insert e.1 (insert (U.val.symm e.2) (hits U S (S e)))
lemma blockers_eq (U : Board n) (e : E n) (t : Fin n) (τ : Times n) :
    free pos forb (toLex (t,e)) (U,τ) ↔
    ∀ j ∈ A U e ∪ hits U M (M e), t ≤ τ j := by
  change (∀ j, forb e (pos U j) → t ≤ τ j) ↔ _
  simp only [A,mem_union,mem_insert,hits,mem_filter,mem_univ,true_and]
  apply forall_congr'
  intro j
  simp only [forb,pos,Equiv.eq_symm_apply]
  tauto
lemma single (U : Board n) (j i : Fin n) :
    forb (pos U i) (pos U j) → i = j := by
  rintro (h|h|h|h)
  · exact h
  · exact U.val.injective h
  · exact plus_inj U h
  · exact minus_inj U h
lemma off (U : Board n) (e : E n) (ne : e ≠ pos U e.1) (t : Fin n) :
    Disjoint (A U e) (hits U M (M e)) ∧
    u t ^ (A U e).card = (u t)^2 * (1-time t * I U S (S e)) := by
  have v : U.val e.1 ≠ e.2 := by intro h; exact ne (Prod.ext rfl h.symm)
  have w : e.1 ≠ U.val.symm e.2 := by simpa [Equiv.eq_symm_apply] using v
  have a : e.1 ∉ hits U S (S e) := by
    simp [hits,S,plus,pos,Fin.ext_iff]; exact fun h => v (Fin.ext h)
  have b : U.val.symm e.2 ∉ hits U S (S e) := by
    simp [hits,S,plus,pos,Fin.ext_iff]; exact fun h => w (Fin.ext h.symm)
  constructor
  · rw [disjoint_left]
    intro i hi hj
    have d := (mem_filter.mp hj).2
    have h1 : i.val + (n-((U.val i).val+1)) = e.1.val + (n-(e.2.val+1)) := by
      simpa [M,minus,plus,pos,Fin.val_rev] using congrArg Fin.val d
    rcases mem_insert.mp hi with rfl' | hi
    · subst i; exact v (Fin.ext (by omega))
    rcases mem_insert.mp hi with rfl' | hi
    · subst i; rw [Equiv.apply_symm_apply] at h1; exact w (Fin.ext (by omega))
    have h2 : i.val + (U.val i).val = e.1.val + e.2.val := congrArg Fin.val (mem_filter.mp hi).2
    have h3 : i = e.1 := Fin.ext (by omega)
    exact a (h3 ▸ hi)
  · rw [A,card_insert_of_notMem (by simp [w,a]),card_insert_of_notMem b,pow_succ,pow_succ,
        hcard U S _ (plus_inj U) t]
    ring
end Timed
