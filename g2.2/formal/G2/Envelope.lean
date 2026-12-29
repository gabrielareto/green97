import G2.Limit
/- The scalar sandwich on good prefixes in Section 6, followed by
   the final estimate for the explicit surrogate in Section 11. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
namespace G2.Envelope
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [DecidableLE R]

/-- At one board size, e bounds the terminal error, b bounds the sum
    of normaliser errors, E is an upper product bound (in the paper
    exp b), and c bounds its excess over one. A common error t also
    bounds the two exceptional masses and the surrogate error. -/
structure Sandwich (Q W F S a u e b E c t : R) : Prop where
  pos : 0 < F
  actual : W = Q*u
  prob : 0 ≤ a ∧ a ≤ 1
  lower : (1-e)*(1-b)*a*F ≤ W
  upper : W ≤ (1+e)*E*a*F
  excess : E ≤ 1+c
  terminal : 0 ≤ e ∧ e ≤ t
  accumulated : 0 ≤ b ∧ b ≤ t
  surplus : 0 ≤ c ∧ c ≤ t
  size : 0 ≤ t ∧ t ≤ 1
  goodA : mag (1-a) ≤ t
  goodU : mag (1-u) ≤ t
  surrogate : mag (S-F) ≤ t*F

omit [DecidableLE R] in
theorem factors {e b E c t : R} (ex : E ≤ 1+c)
    (he : 0 ≤ e ∧ e ≤ t) (hb : 0 ≤ b ∧ b ≤ t)
    (hc : 0 ≤ c ∧ c ≤ t) (ht : 0 ≤ t ∧ t ≤ 1) :
    1-2*t ≤ (1-e)*(1-b) ∧ (1+e)*E ≤ 1+3*t := by
  constructor
  · have := mul_nonneg he.1 hb.1
    grind
  · have := mul_le_mul_of_nonneg_left ex (show 0 ≤ 1+e by grind)
    have := mul_le_mul_of_nonneg_left (show c ≤ 1 by grind) he.1
    grind

theorem toTransfer {Q W F S a u e b E c t : R}
    (d : Sandwich Q W F S a u e b E c t) :
    Limit.TransferAt Q W F S a u (3*t) := by
  have ht := d.size.1
  have fp := le_of_lt d.pos
  have f := mul_nonneg d.prob.1 fp
  have inc : t ≤ 3*t := by grind
  refine ⟨d.pos, d.actual, ?_, le_trans d.goodA inc, le_trans d.goodU inc,
    le_trans d.surrogate (mul_le_mul_of_nonneg_right inc fp)⟩
  obtain ⟨low,high⟩ := factors d.excess d.terminal d.accumulated d.surplus d.size
  have lo := mul_le_mul_of_nonneg_right low f
  have hi := mul_le_mul_of_nonneg_right high f
  have bound := mul_le_mul_of_nonneg_left d.prob.2 (mul_nonneg ht fp)
  have := mul_nonneg ht fp
  have l := d.lower
  have r := d.upper
  apply twoSides.mpr
  grind

theorem finiteError {Q W F S a u e b E c t : R}
    (d : Sandwich Q W F S a u e b E c t) (small : 6*t ≤ 1) :
    0 < S ∧ mag (Q-S) ≤ 42*t*mag S := by
  have h := Limit.finiteError (toTransfer d) (by grind)
  rw [show 42*t = 14*(3*t) by grind]
  exact h

theorem transfer {Q W F S a u e b E c t : Nat → R} (small : Limit.Vanishes t)
    (data : ∃ N : Nat, ∀ n : Nat, N ≤ n →
      Sandwich (Q n) (W n) (F n) (S n) (a n) (u n) (e n) (b n) (E n) (c n) (t n)) :
    Limit.RelativeAtInfinity Q S := by
  have triple : Limit.Vanishes (fun n => 3*t n) := by
    intro ε he
    obtain ⟨x,hx,cx⟩ := Limit.scaledTolerance ε 3 he (by grind)
    obtain ⟨i,hi⟩ := small x hx
    refine ⟨i, ?_⟩
    intro n hn
    obtain ⟨h1,h2⟩ := twoSides.mp (hi n hn)
    apply twoSides.mpr
    grind
  apply Limit.transfer (W := W) (F := F) (a := a) (u := u) triple
  obtain ⟨k,hk⟩ := data
  exact ⟨k, fun n hn => toTransfer (hk n hn)⟩

end G2.Envelope
