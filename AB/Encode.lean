module
public import DataT

@[expose] public section

/- Apache-2.0. Module adaptation for the Simkin bounds. See SOURCES.md for origins and changes. -/
/- Random clocks label actual queens, with no auxiliary objects.
   The hazard depends on past diagonal information only. -/
namespace Timed
open Real Finset QueensEntropy
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} [NeZero n]

def step (d : Data n) (U : Board n) (t : Fin n) (τ : Times n) :=
  ∑ e : E n, charge (free pos forb (toLex (t,e)) (U,τ))
    (event pos (toLex (t,e)) (U,τ)) (z d U t τ e)

omit [NeZero n] in
private lemma idle_equiv (i : Ix n (E n)) (x : Sol n) (k : D n) :
    idle x.1 (ofLex i).1 x.2 k =
    bit (free pos (fun _ f => M f = k) i x) := by
  have he : (∀ j ∈ hits x.1 M k, (ofLex i).1 ≤ x.2 j) ↔
      free pos (fun _ f => M f = k) i x := by
    simp only [hits,mem_filter,mem_univ,true_and,free]
  unfold idle bit
  rw [if_congr he rfl rfl]

omit [NeZero n] in
private lemma pos_inj (U : Board n) : Function.Injective (pos U) := by
  intro i j h
  exact congrArg Prod.fst h

omit [NeZero n] in
private lemma pos_ext (U V : Board n) (h : ∀ i, ∃ k, pos U i = pos V k) : U = V := by
  apply Subtype.ext
  apply Equiv.ext
  intro i
  obtain ⟨k,hk⟩ := h i
  have he : i = k := congrArg Prod.fst hk
  subst k
  exact congrArg Prod.snd hk

private lemma own_free (i : Ix n (E n)) (x : Sol n) :
    event pos i x → free pos forb i x := by
  rintro ⟨j,hj,ht⟩ k hk
  rw [← hj] at hk
  rw [← single x.1 k j hk, ht]

theorem encode [Nonempty (Board n)] (d : Data n) :
    log (Green97.numQueens n) + n * log n ≤
      𝔼 U : Board n, ∑ t : Fin n, 𝔼 τ : Times n, step d U t τ := by
  let ord : LinearOrder (E n) := LinearOrder.lift' (Fintype.equivFin (E n)) (Fintype.equivFin _).injective
  let ordIx : LinearOrder (Ix n (E n)) := inferInstance
  let _ : LT (Ix n (E n)) := ordIx.toLT
  let w (i : Ix n (E n)) (x : Sol n) := z d x.1 (ofLex i).1 x.2 (ofLex i).2
  have hw (i : Ix n (E n)) (x y : Sol n)
      (h : ∀ j, j < i → (event pos j x ↔ event pos j y)) : w i x = w i y := by
    have H (k : D n) : idle x.1 (ofLex i).1 x.2 k = idle y.1 (ofLex i).1 y.2 k := by
      rw [idle_equiv i x k, idle_equiv i y k]
      have he : free pos (fun _ f => M f = k) i x ↔ free pos (fun _ f => M f = k) i y :=
        ⟨history pos _ i x y h, history pos _ i y x (fun j hj => (h j hj).symm)⟩
      unfold bit
      rw [if_congr he rfl rfl]
    simp only [w,z,T,B,part,H]
  have ha (i : Ix n (E n)) (x y : Sol n)
      (h : ∀ j, j < i → (event pos j x ↔ event pos j y)) :
      free pos forb i x ↔ free pos forb i y :=
    ⟨history pos forb i x y h, history pos forb i y x (fun j hj => (h j hj).symm)⟩
  have h := aentropy (free pos forb) (event pos) w (fun _ _ => zp _ _ _ _ _) own_free
    hw ha (decode pos pos_inj pos_ext)
  have he : Green97.numQueens n = Fintype.card (Board n) := by
    rw [Fintype.card_subtype]; rfl
  rw [he]
  have hb : (0:ℝ) < Fintype.card (Board n) := by exact_mod_cast Fintype.card_pos
  have hn := np n
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,
    log_mul hb.ne' (pow_pos hn _).ne', log_pow, ← Equiv.sum_comp toLex,
    Fintype.sum_prod_type] at h
  refine h.trans_eq ?_
  rw [expect_sum_comm]
  apply sum_congr rfl
  intro t _
  unfold step
  simp only [expect_sum_comm]
  apply sum_congr rfl
  intro e _
  rw [prod_avg]
  rfl

end
end Timed
