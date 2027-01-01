import Proof
import Dos
import Referencia

/- Private addendum to the Open Math Agents proof of A000170 (commit
   20028a06d74a1aae2a1affd534ae93f51b28ac26, Apache-2.0).
   Developed by an independent AI reviewer for Gabriel Arellano.
   The source proof and its contributors are credited in LTS.lean.
   No statement placeholder is used as a proof. -/
namespace Puente

open Filter Real OMA.S_oeis_a000170 Cloitre

theorem predicado {n : ℕ} (p : Equiv.Perm (Fin n)) :
    Referencia.Legal p ↔
    ∀ i j : Fin n, i ≠ j →
      |((p i : ℕ) : ℤ) - (p j : ℕ)| ≠ |((i : ℕ) : ℤ) - (j : ℕ)| := by
  constructor
  · rintro ⟨hd,hs⟩ i j ne e
    rcases abs_eq_abs.mp e with h|h
    · exact ne (hd (by dsimp only; omega))
    · exact ne (hs (by dsimp only; omega))
  · intro h
    constructor <;> intro i j e <;> apply Classical.byContradiction <;> intro ne
    · exact h i j ne (abs_eq_abs.mpr (Or.inl (by dsimp only at e; omega)))
    · exact h i j ne (abs_eq_abs.mpr (Or.inr (by dsimp only at e; omega)))

theorem recuento (n : ℕ) : Referencia.cuenta n = a n := by
  unfold Referencia.cuenta a
  apply Nat.card_congr
  exact {
    toFun := fun p => ⟨p.val, (predicado p.val).mp p.property⟩
    invFun := fun p => ⟨p.val, (predicado p.val).mpr p.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem limite (q : ℕ → ℕ) : Referencia.fuerte q ↔
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ => (q n : ℝ) / ((n.factorial : ℝ) / c ^ n)) atTop (nhds 1) := by
  simp only [Referencia.fuerte, Metric.tendsto_nhds, Real.dist_eq, eventually_atTop]

theorem enunciado : Referencia.fuerte Referencia.cuenta ↔ Strong := by
  rw [limite, funext recuento]
  rfl

theorem refutacion : Referencia.refutacion :=
  fun h => OMA.disproof (enunciado.mp h)

theorem positivaDos (m : ℕ) (hm : 1 ≤ m) : 0 < a (6*m+2) := by
  let p : Equiv.Perm (Fin (6*m+2)) :=
    Equiv.ofBijective (SeisDos.indice m hm)
      (Finite.injective_iff_bijective.mp (fun _ _ h => SeisDos.biy hm h))
  have ok : Referencia.Legal p := by
    constructor
    · intro i j e
      exact Classical.byContradiction fun ne => (SeisDos.legal hm ne).1 e
    · intro i j e
      exact Classical.byContradiction fun ne => (SeisDos.legal hm ne).2 e
  unfold a
  exact Nat.card_pos_iff.mpr ⟨⟨⟨p,(predicado p).mp ok⟩⟩,inferInstance⟩

theorem positiva {j : ℕ} (hj : 2 ≤ j) : 0 < a (size j) := by
  obtain ⟨m,hm⟩ := evenSize (j/2-1)
  by_cases e : j = 2*(j/2-1+1)
  · rw [e,hm]
    exact positive6 m
  · have eq : size j = 6*(2*m+1)+2 := by
      calc
        _ = size (2*(j/2-1+1)+1) := congrArg size (by omega)
        _ = _ := by rw [size_step,hm]; omega
    rw [eq]
    exact positivaDos _ (by omega)

noncomputable def delta : ℝ := (Real.log 2 - 3/5)/2

theorem delta_pos : 0 < delta := by
  have h : (2 : ℝ) / 3 ≤ log 2 := by
    convert Real.le_log_one_add_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) using 1 <;> norm_num
  unfold delta
  linarith

theorem aguda {t : ℝ} (ht : 0 < t) (h : t < delta) :
    ∃ᶠ j in atTop, t < gap j := by
  let ε := (delta-t)/2
  have he : 0 < ε := by unfold ε; linarith
  have low : ∃ᶠ j in atTop, delta-ε ≤ U j - reference j := by
    apply frequently_atTop.2
    intro N
    obtain ⟨j,hj,hq⟩ := ((eventually_ge_atTop N).and (sharp_surplus ε he)).exists
    exact ⟨j*12, by omega, hq.2⟩
  exact spikes referenceLift entropyUpper low ht (by unfold ε; linarith)

theorem razon {j : ℕ} (hj : 2 ≤ j) :
    exp (gap j) =
    (Nat.choose (2 * size j) (size j) : ℝ) * (a (size j) : ℝ)^2 /
      (a (2 * size j) : ℝ) := by
  have hp := positiva hj
  have hq := positiva (show 2 ≤ j+1 by omega)
  rw [size_step] at hq
  have identidad (n : ℕ) :
      (Nat.choose (2*n) n : ℝ) * n.factorial * n.factorial = (2*n).factorial := by
    rw [two_mul]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial n n
  unfold gap U u
  rw [size_step, exp_sub, two_mul, exp_add,
      exp_log (by positivity), exp_log (by positivity), ← identidad]
  field_simp

theorem limsup : Referencia.duplicacion Referencia.cuenta := by
  intro t ht N
  have val : exp delta = Real.sqrt 2 * exp (-(3 : ℝ)/10) := by
    apply Real.log_injOn_pos (exp_pos _) (show 0 < Real.sqrt 2 * exp (-(3 : ℝ)/10) by positivity)
    rw [log_exp, log_mul (by positivity) (by positivity),
        log_exp, Real.log_sqrt (by norm_num)]
    unfold delta
    ring
  rw [← val] at ht
  obtain ⟨v,hv,vd⟩ := exists_between (max_lt delta_pos
    (show log (max t 1) < delta by
      rw [Real.log_lt_iff_lt_exp (by positivity)]
      exact max_lt ht (Real.one_lt_exp_iff.mpr delta_pos)))
  obtain ⟨j,hj,hsize⟩ :=
    ((aguda (lt_of_le_of_lt (le_max_left _ _) hv) vd).and_eventually
      ((eventually_ge_atTop 2).and (size_top.eventually (eventually_ge_atTop N)))).exists
  refine ⟨size j, hsize.2, ?_⟩
  rw [recuento, recuento, ← razon hsize.1]
  exact (le_max_left t 1).trans_lt ((Real.log_lt_iff_lt_exp (by positivity)).mp
    ((le_max_right _ _).trans_lt (hv.trans hj)))

end Puente

#print axioms Puente.predicado
#print axioms Puente.recuento
#print axioms Puente.enunciado
#print axioms Puente.refutacion
#print axioms Puente.positiva
#print axioms Puente.aguda
#print axioms Puente.limsup
