module
public import Price
public import DataT
public import SumStage

@[expose] public section

/- Apache-2.0. Module adaptation for the Simkin bounds. See SOURCES.md for origins and changes. -/
/- Pass from a universal bound on the coding cost to the two-sided
   estimate for ordinary queens. The coding inequality is a premise here. -/
open Real Finset QueensEntropy Green97 Filter QD.Queens.StartFit
open scoped BigOperators Classical
noncomputable section
namespace Timed

section Weighted
variable {n : ℕ} [NeZero n] {x : QD.Queens.Label n → ℝ}
open Border.Price

omit [NeZero n] in
lemma pplus (hx : Fitted x) (k : D n) :
    (∑ e : E n, if S e = k then q x e else 0) = 1 - h x k := by
  apply eq_sub_of_add_eq
  rw [add_comm]
  exact balance_plus hx k

omit [NeZero n] in
def fittedData (hn : 1224 ≤ n) (hx : Fitted x) : Data n where
  q := Border.Price.q x
  p k := 1 - h x k
  a := exp (4*76)
  c := exp (-76)
  ha := exp_pos _
  hc := exp_pos _
  hc1 := exp_le_one_iff.mpr (by norm_num)
  qp := qpos hn x
  cap := qcap hn hx
  pn k := by
    rw [← pplus hx k]
    apply sum_nonneg
    intro e _
    split
    · exact (qpos hn x e).le
    · exact le_rfl
  pc k := sub_le_sub_left (hmin hx k) 1
  plus := pplus hx
  minus k := by
    apply eq_sub_of_add_eq
    rw [add_comm]
    exact balance_minus hn hx k
  total := by
    simp only [← pplus hx]
    rw [sum_comm]
    simp only [sum_ite_eq,mem_univ,ite_true]
    rw [Fintype.sum_prod_type]
    simp only [Border.Price.row hx, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

omit [NeZero n] in
private lemma unused (hn : 1224 ≤ n) (hx : Fitted x) (U : Board n)
    (g : E n → D n) (k : D n) :
    (1-I U g k)*log (1-(fittedData hn hx).p k) =
      if ∃ i, g (pos U i) = k then 0 else log (h x k) := by
  simp only [fittedData,sub_sub_cancel,I]
  split <;> simp

private lemma single_stage (hn : 1224 ≤ n) (hx : Fitted x) (U : Board n) :
    (∑ t : Fin n, stage (fittedData hn hx) U t) ≤
      n*(log n-Border.alpha) + K (exp (4*76)) (exp (-76)) * log n + n*log n := by
  let d := fittedData hn hx
  have E : cost d U + (∑ k, (1-I U S k)*log (1-d.p k)) +
      (∑ k, (1-I U M k)*log (1-d.p k)) = -reduced n x - 2*n - n*log n := by
    simp only [d, unused hn hx]
    exact Border.Price.cost hn hx U
  have H : cost d U + (∑ k, (1-I U S k)*log (1-d.p k)) +
      (∑ k, (1-I U M k)*log (1-d.p k)) ≥
      -(n:ℝ)*(1-Border.alpha) - 2*n - n*log n := by
    linarith only [E, Border.Price.upper hn hx]
  apply sub_le_iff_le_add.mp
  apply sum_stage d.p (I U S) (I U M) (cost d U) Border.alpha d.a d.c
    ((∑ t : Fin n, stage d U t) - n*log n) (by omega) d.ha d.hc d.hc1 d.pn d.pc
    d.total (bin U S) (bin U M) H
  rw [sub_add_cancel]
  exact le_rfl
end Weighted

theorem log_upper {n : ℕ} [NeZero n] [Nonempty (Board n)] (hn : 1224 ≤ n)
    (H : ∀ d : Data n, log (numQueens n) + n * log n ≤
      𝔼 U : Board n, ∑ t : Fin n, stage d U t) :
    log (numQueens n) ≤ n*(log n - Border.alpha) + K (exp (4*76)) (exp (-76)) * log n := by
  obtain ⟨x,hx⟩ := fittedAllOrders hn
  have w := expect_le_expect (s:=univ) (fun U _ => single_stage hn hx U)
  rw [Fintype.expect_const] at w
  exact le_of_add_le_add_right ((H (fittedData hn hx)).trans w)


theorem bilateral
    (H : ∀ {n : ℕ} [NeZero n] [Nonempty (Board n)] (_ : 1224 ≤ n) (d : Data n),
      log (numQueens n) + n * log n ≤ 𝔼 U : Board n, ∑ t : Fin n, stage d U t)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (n*exp (-Border.alpha))^n * Real.sqrt n * Real.sqrt (4*Real.pi) * exp (-3/10-ε) ≤
        (numQueens n : ℝ) ∧
      (numQueens n : ℝ) ≤
        (n*exp (-Border.alpha))^n * (n:ℝ)^(K (exp (4*76)) (exp (-76))) := by
  filter_upwards [eventually_ge_atTop 1224,Border.log_lower ε he,
    Border.determinant_lower ε he] with n hn lo posq
  have hn0 : 0 < n := by omega
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn0
  have hp : 0 < numQueens n := counts n ▸ posq.1
  have hp' : 0 < (numQueens n:ℝ) := by exact_mod_cast hp
  let : NeZero n := ⟨hn0.ne'⟩
  let : Nonempty (Board n) := by
    apply Fintype.card_pos_iff.mp
    have eq : numQueens n = Fintype.card (Board n) := by rw [Fintype.card_subtype]; rfl
    rwa [← eq]
  have hi := log_upper hn (H hn)
  have heq : log ((n*exp (-Border.alpha))^n) = (n:ℝ)*(log n - Border.alpha) := by
    rw [log_pow,log_mul hn'.ne' (exp_pos _).ne',log_exp,sub_eq_add_neg]
  constructor
  · have hs : log (4*π) = log (2*π) + log 2 := by
      rw [← log_mul (by positivity : 2*π ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
      congr 1
      ring
    apply (Real.log_le_log_iff (by positivity) hp').mp
    rw [log_mul (by positivity) (exp_pos _).ne',log_exp,log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),heq,log_sqrt hn'.le,log_sqrt (by positivity),hs]
    unfold Border.delta at lo
    linarith only [lo]
  · apply (Real.log_le_log_iff hp' (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),heq,log_rpow hn']
    exact hi

end Timed
