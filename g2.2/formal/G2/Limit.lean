import G2.Base
/- The last relative-error step for the ordinary-board target.
   All quantities are scalars. No hypothesis about the desired ratio
   is used. The error envelope and the two laws must be constructed. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
namespace G2.Limit
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [DecidableLE R]

/-- Q counts solutions, W is the raw good mass, a and u are good
    probabilities under the auxiliary and true laws. F is the balanced
    prediction, S its explicit numerical surrogate. -/
structure TransferAt (Q W F S a u h : R) : Prop where
  pos : 0 < F
  actual : W = Q*u
  auxiliary : mag (W-F*a) ≤ h*F
  goodA : mag (1-a) ≤ h
  goodU : mag (1-u) ≤ h
  surrogate : mag (S-F) ≤ h*F

def Vanishes (h : Nat → R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → mag (h n) ≤ ε

/-- Epsilon form of Q - S = o(S) at infinity, without division.
    This predicate does not import the Mathlib asymptotics API. -/
def RelativeAtInfinity (Q S : Nat → R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n →
    mag (Q n - S n) ≤ ε * mag (S n)

theorem weightedGap {Q W F S a u h : R} (data : TransferAt Q W F S a u h) :
    mag ((Q-F)*u) ≤ 3*h*F := by
  obtain ⟨fp,hw,ha,aa,uu,_⟩ := data
  have f0 := le_of_lt fp
  obtain ⟨e1,e2⟩ := twoSides.mp ha
  obtain ⟨a1,a2⟩ := twoSides.mp aa
  obtain ⟨u1,u2⟩ := twoSides.mp uu
  have := mul_le_mul_of_nonneg_right a1 f0
  have := mul_le_mul_of_nonneg_right a2 f0
  have := mul_le_mul_of_nonneg_right u1 f0
  have := mul_le_mul_of_nonneg_right u2 f0
  rw [hw] at e1 e2
  apply twoSides.mpr
  grind

theorem finiteError {Q W F S a u h : R} (data : TransferAt Q W F S a u h)
    (small : 2*h ≤ 1) : 0 < S ∧ mag (Q-S) ≤ 14*h*mag S := by
  have fp := data.pos
  have h0 := le_trans (positive (1-u)) data.goodU
  obtain ⟨_,u2⟩ := twoSides.mp data.goodU
  have gap := weightedGap data
  have half : 1 ≤ 2*u := by grind
  have fh := mul_le_mul_of_nonneg_right small (le_of_lt fp)
  obtain ⟨s1,s2⟩ := twoSides.mp data.surrogate
  have fs : F ≤ 2*S := by grind
  have sp : 0 < S := by grind
  have mid : mag (Q-F) ≤ 6*h*F := by
    obtain ⟨e1,e2⟩ := twoSides.mp gap
    apply twoSides.mpr
    by_cases sign : 0 ≤ Q-F
    · have := mul_le_mul_of_nonneg_left half sign
      grind
    · have := mul_le_mul_of_nonneg_left half (show 0 ≤ F-Q by grind)
      grind
  refine ⟨sp, ?_⟩
  have := mul_le_mul_of_nonneg_left fs h0
  have sides := twoSides.mp mid
  rw [show mag S = S by simp [mag,le_of_lt sp]]
  apply twoSides.mpr
  grind

omit [DecidableLE R] in
theorem scaledTolerance (ε c : R) (he : 0 < ε) (hc : 0 < c) :
    ∃ t : R, 0 < t ∧ c*t = ε := by
  refine ⟨ε/c, ?_⟩
  have ht : c*(ε/c) = ε := by
    rw [Field.div_eq_mul_inv]
    calc
      _ = ε*(c*c⁻¹) := by grind
      _ = ε := by rw [Field.mul_inv_cancel (show c ≠ 0 by grind)]; grind
  refine ⟨?_, ht⟩
  apply (mul_lt_mul_iff_of_pos_left hc).mp
  rw [ht]
  grind

theorem transfer {Q W F S a u h : Nat → R} (small : Vanishes h)
    (data : ∃ N : Nat, ∀ n : Nat, N ≤ n →
      TransferAt (Q n) (W n) (F n) (S n) (a n) (u n) (h n)) :
    RelativeAtInfinity Q S := by
  intro ε he
  obtain ⟨x,hx,cx⟩ := scaledTolerance (1:R) 2 (by grind) (by grind)
  obtain ⟨y,hy,cy⟩ := scaledTolerance ε 14 he (by grind)
  obtain ⟨i,hi⟩ := small x hx
  obtain ⟨j,hj⟩ := small y hy
  obtain ⟨k,hk⟩ := data
  refine ⟨i+j+k, ?_⟩
  intro n hn
  have h1 := (twoSides.mp (hi n (by omega))).2
  have h2 := (twoSides.mp (hj n (by omega))).2
  have lim : 2*h n ≤ 1 := by grind
  have scale : 14*h n ≤ ε := by grind
  exact le_trans (finiteError (hk n (by omega)) lim).2
    (mul_le_mul_of_nonneg_right scale (positive (S n)))

end G2.Limit
