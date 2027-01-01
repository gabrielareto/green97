module

public import Std

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
namespace G2
variable {R I J : Type} [Field R]
def addUp (s : List I) (f : I → R) : R := match s with
  | [] => 0
  | i :: t => f i + addUp t f
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [DecidableLE R]

def mag (x : R) : R := if 0 ≤ x then x else -x
end G2

namespace G2
variable {R I Ω J : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def word (f : I → R) : List I → R
  | [] => 1
  | i::D => f i * word f D

def joint (s : List Ω) (w : Ω → R) (bit : Ω → I → R) (D : List I) :=
  addUp s (fun ω => w ω * word (bit ω) D)
end G2

namespace G2
variable {R I : Type} [Field R]

def info (log : R → R) (x y : R) := x * log (x/y) - x + y

def kl (log : R → R) (s : List I) (p q : I → R) :=
  addUp s (fun i => p i * log (p i / q i))
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

structure LogLaw (log : R → R) : Prop where
  quot (x y : R) (hx : 0 < x) (hy : 0 < y) : log (x/y) = log x - log y
  tangent (x : R) (hx : 0 < x) : log x ≤ x - 1
end G2

namespace G2
variable {R I Ω J : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [DecidableLE R]

variable [DecidableEq I]

def raw (L : List (R × List I)) (V : List I → R) :=
  addUp L (fun e => e.1 * V e.2)

def hit (i j : I) : R := if i = j then 1 else 0

def occ (L : List (R × List I)) (i : I) : R :=
  addUp L (fun e => addUp e.2 (fun j => hit i j))

def sizeR (L : List I) := addUp L (fun _ => (1:R))

structure Sparse (L : List (R × List I)) (idx : List I) (k : Nat) (K H : R) : Prop where
  once : idx.Nodup
  inside : ∀ e ∈ L, ∀ i ∈ e.2, i ∈ idx
  simple : ∀ e ∈ L, e.2.Nodup
  width : ∀ e ∈ L, e.2.length ≤ k
  coeff : ∀ e ∈ L, mag e.1 ≤ K
  times : ∀ i ∈ idx, occ L i ≤ H
end G2

namespace G2
variable {R I Ω J : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
def norm (w : Ω → R) (p : R) (ω : Ω) := w ω / p
end G2

namespace G2
variable {R I Ω J : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [DecidableLE R]

variable [DecidableEq I]

def constant8 (K H A B D : R) := K*H * (K*H*A) * (8*B*B*6*D)
/-- The two elementary exponential facts used to convert log cost to a tail. -/
structure ExpLink (log exp : R → R) : Prop where
  nn : ∀ x, 0 ≤ exp x
  upper : ∀ p x, 0 < p → log p ≤ x → p ≤ exp x
end G2

namespace G2.Marker

variable {R I O H Ω : Type} [Field R]

/-- Cast of a small cardinal into the coefficient field. -/
def num : Nat → R
  | 0 => 0
  | k+1 => num k + 1
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a r : R}
def beta : Nat → R
  | 0 => 1
  | k+1 => beta k / 6
/- Complete data for one owner, one exposure stage and one full solution.
   The owner is represented by none. The other a−1 objects are some i.
   The random order is projected onto two indicator functions, earlier and
   next. Its retained hypotheses are transposition symmetry, the two exact
   counts and disjointness. No conditional probability is an input. -/
structure Stage (O H : Type) (a r : R) where
  pop : List O
  hist : List H
  mass : H → R
  earlier : H → Option O → R
  next : H → Option O → R
  once : pop.Nodup
  full : ∀ i, i ∈ pop
  size : num pop.length = a-1
  norm : addUp hist mass = 1
  nonneg : ∀ h, 0 ≤ mass h
  earlyBit : ∀ h i, earlier h i = 0 ∨ earlier h i = 1
  nextBit : ∀ h i, next h i = 0 ∨ next h i = 1
  apart : ∀ h i, earlier h i * next h i = 0
  earlyCount : ∀ h, earlier h none + addUp pop (fun i => earlier h (some i)) = r
  nextCount : ∀ h, next h none + addUp pop (fun i => next h (some i)) = 1
  symm : ∀ i j, ∃ σ : H → H, (hist.map σ).Perm hist ∧
    ∀ h, mass (σ h) = mass h ∧ earlier (σ h) i = earlier h j ∧
      next (σ h) i = next h j ∧ ∀ k, k ≠ i → k ≠ j →
        earlier (σ h) k = earlier h k ∧ next (σ h) k = next h k

namespace Stage

/-- true selects "owner next", false selects "owner pending". -/
def status (t : Stage O H a r) (m : Bool) (h : H) (i : Option O) : R :=
  if m then t.next h i else 1 - t.earlier h i
def prob (t : Stage O H a r) (m : Bool) (i : Option O) : R :=
  addUp t.hist (fun h => t.mass h * t.status m h i)
def gate (m : Bool) (i : I) : List I := if m then [i] else []
end Stage
end G2.Marker

namespace G2
variable {R I Ω J : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

open Marker

structure History (sol : List Ω) (w : Ω → R) (bit : Ω → I → R) (i : I) (a r : R) where
  O : Type
  T : Type
  J : Type
  dec : DecidableEq O
  ord : Ω → Stage O T a r
  slot : Ω → I → O
  inj : ∀ ω x y, x ≠ i → y ≠ i → bit ω x ≠ 0 → bit ω y ≠ 0 →
    slot ω x = slot ω y → x = y
  states : List J
  trace : Ω → T → J
  seen : J → I → R
  boolean : ∀ j x, seen j x = 0 ∨ seen j x = 1
  observation : ∀ ω h x, x ≠ i → seen (trace ω h) x =
    bit ω x * (ord ω).earlier h (some (slot ω x))
  dist : Bool → J → R
  nn : ∀ m j, 0 ≤ dist m j
  unit : ∀ m, addUp states (dist m) = 1
  support : ∀ j, 0 < dist true j → 0 < dist false j
  push : ∀ (m : Bool) (f : J → R),
    addUp states (fun j => dist m j * f j) =
    addUp sol (fun ω => w ω * word (bit ω) (Stage.gate m i) *
      addUp (ord ω).hist (fun h => (ord ω).mass h * (ord ω).status m h none *
         f (trace ω h))) /
    addUp sol (fun ω => w ω * word (bit ω) (Stage.gate m i) * (ord ω).prob m none)
/-- Finite data needed from the previous lemma for one conditional law.
    Only the nonnegative costs of the relevant markers are retained. -/
def Ledger (log : R → R) (sol : List Ω) (w : Ω → R) (bit : Ω → I → R)
    (ref : I → R) (idx : List I) (k : Nat) (budget : R) : Prop :=
  ∃ (a ds : R) (stages : List Nat) (delta rows : Nat → R) (g : Nat → I → R),
    2 ≤ a ∧ 6 * num k ≤ a ∧ 0 ≤ ds ∧ a ≤ 6 * sizeR stages ∧
    ds + addUp stages delta ≤ budget ∧
    addUp idx (fun i => info log (joint sol w bit [i]) (ref i)) ≤ ds ∧
    ∀ j ∈ stages, 0 ≤ delta j ∧ a ≤ 3*rows j ∧ rows j < a ∧
      addUp idx (g j) ≤ a*delta j ∧
      ∀ i ∈ idx, 0 ≤ g j i ∧ (0 < joint sol w bit [i] →
        ∃ h : History sol w bit i a (rows j),
          joint sol w bit [i] * kl log h.states (h.dist true) (h.dist false) ≤ g j i)

variable [DecidableLE R]

def OnFamilies (log : R → R) (s : List Ω) (w : Ω → R) (bit : Ω → I → R)
    (ref : I → R) (idx : List I) (k : Nat) (D n h : R) : Prop :=
  ∀ E : Ω → Bool, let u := s.filter E
    let p := addUp u w
    0 < p → Ledger log u (norm w p) bit ref idx k (D*(n*h-log p))
end G2

namespace G2
variable {R I Ω J : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

open Marker

def powN (x : R) : Nat → R
  | 0 => 1
  | l+1 => powN x l * x
variable [DecidableLE R] [DecidableEq I]
/-- These conditions are imposed before the solution is sampled.
    A separate list may use a different deterministic support. -/
def Admissible (log : R → R) (s : List Ω) (w : Ω → R) (bit : Ω → I → R)
    (ref : I → R) (k : Nat) (K H A D n h : R) (L : List (R × List I)) :=
  ∃ idx, Sparse L idx k K H ∧ sizeR idx ≤ A*n ∧ OnFamilies log s w bit ref idx k D n h

structure Setting (log exp : R → R) (s : List Ω) (w : Ω → R) (bit : Ω → I → R)
    (ref : I → R) (k : Nat) (K H A B D n : R) : Prop where
  law : LogLaw log
  link : ExpLink log exp
  positive : 0 < n
  coeff : 0 < K
  times : 0 < H
  labels : 0 < A
  invBound : 1 ≤ B
  factor : 1 ≤ B * beta k
  cost : 0 < D
  nn : ∀ ω, 0 ≤ w ω
  unit : addUp s w = 1
  boolean : ∀ ω i, bit ω i = 0 ∨ bit ω i = 1
  reference : ∀ i, 0 < ref i ∧ ref i ≤ 1
end G2

namespace G2.Queens

def total : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k+1, f => total k f + f k
/-- Four bands of equal width. The central 0 to 3 positions have value zero. -/
def a (n i : Nat) : Int :=
  let m := n / 4
  if i < m then 1 else if i < 2*m then -1 else
  if i < n-2*m then 0 else if i < n-m then -1 else 1
def weight (n i j : Nat) : Int := 16 - a n i * a n j
/-- The order on the diagonal class is unrestricted. A fixed integer
    difference, or sum, determines a single offset and orientation.
    "inside" makes the two signs of ordinary integer arithmetic explicit. -/
def along (n h i : Nat) (b c : Bool) : Nat × Nat :=
  let x := if b then i+h else i
  let y := if b then i else i+h
  (x, if c then n-1-y else y)

def label (c : Bool) (x y : Nat) : Int :=
  if c then (y:Int)+x else (y:Int)-x
end G2.Queens

/- Frozen comparison questions only. Intentional holes are excluded from proof imports.
   Adapted from G2.2 Targets, Limit and Envelope at ccdf9a42 by ChatGPT via Codex.
   These regression targets share provenance with the proofs. -/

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
