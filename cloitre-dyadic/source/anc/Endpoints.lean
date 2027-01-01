import DyadicBound
open Filter Real
theorem Reviewed.negative : ¬ Referencia.fuerte Referencia.cuenta := Puente.refutacion
theorem Reviewed.quantitative :
    ∀ t : ℝ, t < Real.sqrt 2 * Real.exp (-(3 : ℝ)/10) →
    ∀ N : ℕ, ∃ j : ℕ, 2 ≤ j ∧ N ≤ 2^j ∧
    t < (Nat.choose (2*2^j) (2^j) : ℝ) * (Referencia.cuenta (2^j) : ℝ)^2 /
          (Referencia.cuenta (2*2^j) : ℝ) := Puente.dyadicBound
theorem Reviewed.bound {c K : ℝ} (hc : 0 < c) (hk : 0 < K)
    (fit : Tendsto (fun n : ℕ => (Referencia.cuenta n : ℝ) / ((n.factorial : ℝ) / c ^ n))
      atTop (nhds K)) : Real.sqrt 2 * exp (-(3 : ℝ)/10) ≤ K :=
  Puente.prefactor Puente.limsup hc hk fit
#check @Reviewed.negative
#check @Reviewed.quantitative
#check @Reviewed.bound
#print axioms Reviewed.negative
#print axioms Reviewed.quantitative
#print axioms Reviewed.bound
