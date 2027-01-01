module
public import Solution
@[expose] public section

namespace Referencia

def Legal {n : ℕ} (p : Equiv.Perm (Fin n)) : Prop :=
  Function.Injective (fun i => ((p i).val : ℤ) - (i.val : ℤ)) ∧
  Function.Injective (fun i => ((p i).val : ℤ) + (i.val : ℤ))

noncomputable def cuenta (n : ℕ) : ℕ :=
  Nat.card {p : Equiv.Perm (Fin n) // Legal p}

def fuerte (q : ℕ → ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    |(q n : ℝ) / ((n.factorial : ℝ) / c ^ n) - 1| < ε

def refutacion : Prop := ¬ fuerte cuenta

def duplicacion (q : ℕ → ℕ) : Prop :=
  ∀ t : ℝ, t < Real.sqrt 2 * Real.exp (-(3 : ℝ)/10) →
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    t < (Nat.choose (2*n) n : ℝ) * (q n : ℝ)^2 / (q (2*n) : ℝ)

def transferencia : Prop :=
  ∀ F S Q W a u ε b t : ℝ,
  0 < F → 0 ≤ a → a ≤ 1 → W = Q*u →
  (1-ε)*(1-b)*a*F ≤ W → W ≤ (1+ε)*Real.exp b*a*F →
  0 ≤ ε → ε ≤ t → 0 ≤ b → b ≤ t → Real.exp b - 1 ≤ t →
  |1-a| ≤ t → |1-u| ≤ t → |S-F| ≤ t*F → 6*t ≤ 1 →
  |Q-S| ≤ 42*t*|S|

end Referencia

/- The remaining dyadic sizes have the form 6m+2, m ≥ 1.
   In zero-based coordinates, use odd columns in order, then
   2, 0, 6, 8, ..., 6m, 4. -/
namespace SeisDos

def col (m i : Nat) : Nat :=
  if i < 3*m+1 then 2*i+1
  else if i = 3*m+1 then 2
  else if i = 3*m+2 then 0
  else if i = 6*m+1 then 4
  else 2*(i-(3*m+1))+2

theorem acotada {m i : Nat} (hm : 1 ≤ m) (hi : i < 6*m+2) :
    col m i < 6*m+2 := by unfold col; (repeat' split) <;> omega

set_option maxHeartbeats 1500000 in
theorem separada {m i j : Nat} (hm : 1 ≤ m) (hi : i < 6*m+2) (hj : j < 6*m+2)
    (hne : i ≠ j) :
    col m i ≠ col m j ∧
    (col m i : Int) - i ≠ (col m j : Int) - j ∧
    (col m i : Int) + i ≠ (col m j : Int) + j := by
  unfold col
  (repeat' split) <;> omega

def indice (m : Nat) (hm : 1 ≤ m) (i : Fin (6*m+2)) : Fin (6*m+2) :=
  ⟨col m i.val, acotada hm i.isLt⟩

theorem biy {m : Nat} (hm : 1 ≤ m) {i j : Fin (6*m+2)}
    (h : indice m hm i = indice m hm j) : i = j := by
  apply Fin.ext
  exact Classical.byContradiction fun ne =>
    (separada hm i.isLt j.isLt ne).1 (congrArg Fin.val h)

theorem legal {m : Nat} (hm : 1 ≤ m) {i j : Fin (6*m+2)}
    (hne : i ≠ j) :
    ((indice m hm i).val : Int) - i.val ≠ ((indice m hm j).val : Int) - j.val ∧
    ((indice m hm i).val : Int) + i.val ≠ ((indice m hm j).val : Int) + j.val :=
  (separada hm i.isLt j.isLt (fun h => hne (Fin.ext h))).2

end SeisDos
#print axioms SeisDos.legal
#print axioms SeisDos.biy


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
    convert! Real.le_log_one_add_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) using 1 <;> norm_num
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

