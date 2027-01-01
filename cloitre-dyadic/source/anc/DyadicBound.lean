import Puente
namespace Puente
open Filter Real OMA.S_oeis_a000170 Cloitre
theorem dyadicBound : ∀ t : ℝ, t < Real.sqrt 2 * Real.exp (-(3 : ℝ)/10) →
    ∀ N : ℕ, ∃ j : ℕ, 2 ≤ j ∧ N ≤ 2^j ∧
    t < (Nat.choose (2*2^j) (2^j) : ℝ) * (Referencia.cuenta (2^j) : ℝ)^2 /
          (Referencia.cuenta (2*2^j) : ℝ) := by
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
  refine ⟨j,hsize.1,hsize.2, ?_⟩
  rw [recuento, recuento]
  change t < (Nat.choose (2*size j) (size j) : ℝ) * (a (size j) : ℝ)^2 / (a (2*size j) : ℝ)
  rw [← razon hsize.1]
  exact (le_max_left t 1).trans_lt ((Real.log_lt_iff_lt_exp (by positivity)).mp
    ((le_max_right _ _).trans_lt (hv.trans hj)))


theorem prefactor {q : ℕ → ℕ} (h : Referencia.duplicacion q)
    {c K : ℝ} (hc : 0 < c) (hk : 0 < K)
    (fit : Tendsto (fun n : ℕ => (q n : ℝ) / ((n.factorial : ℝ) / c ^ n))
      atTop (nhds K)) : Real.sqrt 2 * exp (-(3 : ℝ)/10) ≤ K := by
  let R (n : ℕ) := (q n : ℝ) / ((n.factorial : ℝ) / c ^ n)
  have f : Tendsto R atTop (nhds K) := fit
  have two : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  have conv : Tendsto (fun n => R n ^ 2 / R (2*n)) atTop (nhds K) := by
    have a1 := (f.pow 2).div (f.comp two) hk.ne'
    rw [show K^2/K = K by field_simp] at a1
    exact a1
  by_contra! hh
  obtain ⟨t,kt,tb⟩ := exists_between hh
  obtain ⟨N,hN⟩ := eventually_atTop.1 (conv.eventually (gt_mem_nhds kt))
  obtain ⟨n,hn,win⟩ := h t tb N
  have loss : R n ^ 2 / R (2*n) < t := hN n hn
  have eq : (Nat.choose (2*n) n : ℝ) * n.factorial * n.factorial = (2*n).factorial := by
    rw [two_mul]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial n n
  have pos : 0 < (q (2*n) : ℝ) := by
    by_contra! he
    rw [le_antisymm he (by positivity), div_zero] at win
    linarith
  apply (not_lt_of_ge (le_of_lt win))
  calc
    _ = R n ^ 2 / R (2*n) := by
      unfold R
      rw [← eq, pow_mul]
      have hch : 0 < (Nat.choose (2*n) n : ℝ) := by
        exact_mod_cast Nat.choose_pos (show n ≤ 2*n by omega)
      field_simp
      <;> ring
    _ < _ := loss
end Puente
#print axioms Puente.dyadicBound
#print axioms Puente.prefactor
#print axioms Puente.razon
#print axioms Puente.positivaDos
#print axioms Puente.delta_pos
#print axioms Puente.limite
