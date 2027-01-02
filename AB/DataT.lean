module
public import Front

@[expose] public section

/- Apache-2.0. Module adaptation for the Simkin bounds. See SOURCES.md for origins and changes. -/
open Real Finset QueensEntropy SimkinDynamic
open scoped BigOperators Classical
noncomputable section
namespace Timed
variable {n : ℕ} [NeZero n]

structure Data (n : ℕ) where
  q : E n → ℝ
  p : D n → ℝ
  a : ℝ
  c : ℝ
  ha : 0 < a
  hc : 0 < c
  hc1 : c ≤ 1
  qp : ∀ e, 0 < q e
  cap : ∀ e, q e ≤ a / n
  pn : ∀ k, 0 ≤ p k
  pc : ∀ k, p k ≤ 1-c
  plus : ∀ k, (∑ e : E n, if S e = k then q e else 0) = p k
  minus : ∀ k, (∑ e : E n, if M e = k then q e else 0) = p k
  total : ∑ k, p k = (n:ℝ)

variable (d : Data n) (U : Board n) (t : Fin n) (τ : Times n)
def l (k : D n) := ell (d.p k) (time t)
def part (e : E n) := d.q e / l d t (M e) * idle U t τ (M e)
def B (k : D n) := ∑ e : E n, if S e = k then part d U t τ e else 0
def T (k : D n) := weight (d.p k) (time t) (B d U t τ k)
def z (e : E n) := d.q e / ((n:ℝ) * (u t)^2 * l d t (S e) * l d t (M e)) * T d U t τ (S e)
def G (k : D n) := frac (d.p k) (time t) (I U S k)
def rmain (e : E n) := G d U t (S e) * part d U t τ e * T d U t τ (S e)
def lmain (i : Fin n) := log (d.q (pos U i)) - (log n + 2 * log (u t)) -
  log (l d t (S (pos U i))) - log (l d t (M (pos U i))) + log (T d U t τ (S (pos U i)))
def cost (d : Data n) (U : Board n) := ∑ i, log (d.q (pos U i))
def stage (d : Data n) (U : Board n) (t : Fin n) :=
  ((n:ℝ) + d.a/(u t*d.c^3) - cost d U + (n:ℝ)*(log n + 2*log (u t)) + d.a/d.c^2 -
    (∑ k, F (d.p k) (I U S k) (time t)) - (∑ k, F (d.p k) (I U M k) (time t))) / (n:ℝ)

lemma np (n : ℕ) [NeZero n] : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
lemma lmin (k : D n) : d.c ≤ l d t k := by
  unfold l ell
  linarith [mul_le_of_le_one_left (d.pn k) (time1 t),d.pc k]
lemma lp (k : D n) : 0 < l d t k := d.hc.trans_le (lmin d t k)
omit [NeZero n] in
lemma pp (k : D n) : d.p k < 1 := by linarith [d.pc k,d.hc]
lemma bn (k : D n) : 0 ≤ B d U t τ k := by
  apply sum_nonneg
  intro e _
  split
  · apply mul_nonneg (div_pos (d.qp e) (lp d t _)).le
    unfold idle bit; split <;> norm_num
  · exact le_rfl
lemma tp (k : D n) : 0 < T d U t τ k :=
  one_div_pos.mpr (add_pos_of_pos_of_nonneg (lp d t k) (mul_nonneg (time0 t) (bn d U t τ k)))
lemma zp (e : E n) : 0 < z d U t τ e :=
  mul_pos (div_pos (d.qp e) (mul_pos (mul_pos (mul_pos (np n) (pow_pos (u_pos t) 2))
    (lp d t _)) (lp d t _))) (tp d U t τ _)
end Timed
