import G2.Envelope
/- Independent private addendum to G2.2. The hypotheses here are still
   conditional. The quotient is justified by eventual positivity of S. -/
set_option autoImplicit false
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open G2

namespace Cotejo
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [DecidableLE R]

theorem cociente {Q S ε : R} (pos : 0 < S)
    (bound : mag (Q-S) ≤ ε * mag S) : mag (Q/S - 1) ≤ ε := by
  rw [show mag S = S by simp [mag,le_of_lt pos]] at bound
  obtain ⟨hl,hu⟩ := twoSides.mp bound
  have eq : Q/S * S = Q := by
    rw [Field.div_eq_mul_inv]
    calc
      _ = Q * (S * S⁻¹) := by grind
      _ = _ := by rw [Field.mul_inv_cancel (show S ≠ 0 by grind)]; grind
  apply twoSides.mpr
  constructor <;> apply (mul_le_mul_iff_of_pos_right pos).mp <;> grind

theorem transferencia {Q W F S a u e b E c t : Nat → R}
    (small : Limit.Vanishes t)
    (data : ∃ N : Nat, ∀ n : Nat, N ≤ n →
      Envelope.Sandwich (Q n) (W n) (F n) (S n) (a n) (u n) (e n) (b n)
        (E n) (c n) (t n)) :
    ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n →
      0 < S n ∧ mag (Q n / S n - 1) < ε := by
  intro ε he
  obtain ⟨x,hx,cx⟩ := Limit.scaledTolerance (1:R) 6 (by grind) (by grind)
  obtain ⟨y,hy,cy⟩ := Limit.scaledTolerance ε 2 he (by grind)
  obtain ⟨k,hk⟩ := Envelope.transfer small data y hy
  obtain ⟨i,hi⟩ := small x hx
  obtain ⟨j,hj⟩ := data
  refine ⟨i+j+k, ?_⟩
  intro n hn
  have h1 := (twoSides.mp (hi n (by omega))).2
  have pos := (Envelope.finiteError (hj n (by omega)) (by grind)).1
  exact ⟨pos, lt_of_le_of_lt (cociente pos (hk n (by omega))) (by grind)⟩
end Cotejo
#print axioms Cotejo.cociente
#print axioms Cotejo.transferencia
