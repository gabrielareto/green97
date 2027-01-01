import G2.Envelope
/- Independent private addendum to G2.2. The hypotheses here are still
   conditional. The quotient is justified by eventual positivity of S. -/
set_option autoImplicit false
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open G2

namespace Cotejo
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [DecidableLE R]

theorem transferencia {Q W F S a u e b E c t : Nat → R}
    (small : Limit.Vanishes t)
    (data : ∃ N : Nat, ∀ n : Nat, N ≤ n →
      Envelope.Sandwich (Q n) (W n) (F n) (S n) (a n) (u n) (e n) (b n)
        (E n) (c n) (t n)) :
    ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n →
      0 < S n ∧ mag (Q n / S n - 1) < ε := by
  sorry
end Cotejo
