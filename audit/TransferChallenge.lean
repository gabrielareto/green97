/- Frozen comparison questions only. Intentional holes are excluded from proof imports.
   Adapted from G2.2 Targets, Limit and Envelope at ccdf9a42 by ChatGPT via Codex.
   These regression targets share provenance with the proofs. -/
import G2.Uniform
import G2.Queens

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

theorem transfer {Q W F S a u h : Nat → R} (small : Vanishes h)
    (data : ∃ N : Nat, ∀ n : Nat, N ≤ n →
      TransferAt (Q n) (W n) (F n) (S n) (a n) (u n) (h n)) :
    RelativeAtInfinity Q S := by sorry
end G2.Limit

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

theorem transfer {Q W F S a u e b E c t : Nat → R} (small : Limit.Vanishes t)
    (data : ∃ N : Nat, ∀ n : Nat, N ≤ n →
      Sandwich (Q n) (W n) (F n) (S n) (a n) (u n) (e n) (b n) (E n) (c n) (t n)) :
    Limit.RelativeAtInfinity Q S := by sorry
end G2.Envelope

/- Public statement checks. These are ascriptions to the actual functions
   in the package, using the unnormalised finite probability sum on the left.
   Definitions, especially Admissible, must be inspected separately. -/
set_option autoImplicit false
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered G2
namespace Targets
variable {R I Ω : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [DecidableLE R] [DecidableEq I]
  {log exp : R → R} {s : List Ω} {w : Ω → R} {bit : Ω → I → R}
  {ref : I → R} {k : Nat} {K H A B D n h t : R}

theorem oneList (cfg : Setting log exp s w bit ref k K H A B D n)
    (L : List (R × List I))
    (ok : Admissible log s w bit ref k K H A D n h L)
    (ht : 0 ≤ t) (cut : 2*constant8 K H A B D*h ≤ t*t) :
    addUp (s.filter fun ω =>
      decide (t ≤ mag (raw L (word (bit ω))/n - raw L (word ref)/n))) w
      ≤ 2 * exp (-(n*t*t)/(2*constant8 K H A B D)) := by sorry

theorem manyLists (cfg : Setting log exp s w bit ref k K H A B D n)
    (pos : ∀ x, 0 < exp x) (inv : ∀ x, log (exp x) = x)
    (batch : List (List (R × List I)))
    (data : ∀ L ∈ batch, Admissible log s w bit ref k K H A D n (t*t*(t*t)) L)
    {m q b : Nat} {y : R} (hy : 1 ≤ y) (hn : n = powN y (q+4))
    (ht : t*y = 1) (threshold : 2*constant8 K H A B D ≤ y)
    (large : 2*constant8 K H A B D*Marker.num m*Marker.num (q+4) ≤ y)
    (poly : 2*sizeR batch * powN n b ≤ powN n m) :
    powN n b * addUp (s.filter fun ω =>
      batch.any (fun L => decide (t ≤ mag (raw L (word (bit ω))/n - raw L (word ref)/n)))) w ≤ 1 := by sorry

open G2.Queens in
theorem feasibility (n : Nat) (hn : 4 ≤ n) :
    (∀ i j, 15 ≤ weight n i j ∧ weight n i j ≤ 17) ∧
    (∀ i, total n (weight n i) = 16*(n:Int) ∧
          total n (fun j => weight n j i) = 16*(n:Int)) ∧
    (∀ c l, (∃ x y, x < n ∧ y < n ∧ label c x y = l) →
      ∃ (h : Nat) (b : Bool), h < n ∧
      (∀ x y, (x < n ∧ y < n ∧ label c x y = l) ↔
         ∃ i < n-h, along n h i b c = (x,y)) ∧
      (∀ i j, i < n-h → j < n-h → along n h i b c = along n h j b c → i = j) ∧
      2 * total (n-h) (fun i =>
        weight n (along n h i b c).1 (along n h i b c).2) ≤ 31*(n:Int)) := by sorry

omit [DecidableLE R] in
/-- For P with unit row and column sums and u=1/m, test a lower
    bound on the unshifted block Hessian on the orthogonal complement
    of (1,-1). All sums below are the ordinary finite sums.
    No symmetry of P, determinant identity or permanent estimate assumed. -/
theorem spectral {J : Type} (ix : List J) (p : J → J → R) (u δ : R)
    (hu : addUp ix (fun _ => u) = 1)
    (row : ∀ i, addUp ix (p i) = 1) (col : ∀ j, addUp ix (fun i => p i j) = 1)
    (small : δ < 1)
    (lower : ∀ v w : J → R, addUp ix v = addUp ix w →
      δ * (addUp ix (fun i => v i*v i) + addUp ix (fun j => w j*w j)) ≤
      addUp ix (fun i => v i*v i) + addUp ix (fun j => w j*w j) +
      2 * addUp ix (fun i => v i * addUp ix (fun j => p i j * w j)))
    (x : J → R) :
    addUp ix (fun i =>
      (addUp ix (fun j => (p i j - u)*x j)) * (addUp ix (fun j => (p i j - u)*x j))) ≤
      (1-δ)*(1-δ) * addUp ix (fun j => x j*x j) := by sorry
end Targets
