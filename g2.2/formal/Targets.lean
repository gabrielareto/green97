import G2.Endpoint
import G2.Budget
import G2.Uniform
import G2.Queens
import G2.Ordinary
import G2.Limit
import G2.Envelope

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
      ≤ 2 * exp (-(n*t*t)/(2*constant8 K H A B D)) :=
  lemma8Exposure cfg ok ht cut

theorem manyLists (cfg : Setting log exp s w bit ref k K H A B D n)
    (pos : ∀ x, 0 < exp x) (inv : ∀ x, log (exp x) = x)
    (batch : List (List (R × List I)))
    (data : ∀ L ∈ batch, Admissible log s w bit ref k K H A D n (t*t*(t*t)) L)
    {m q b : Nat} {y : R} (hy : 1 ≤ y) (hn : n = powN y (q+4))
    (ht : t*y = 1) (threshold : 2*constant8 K H A B D ≤ y)
    (large : 2*constant8 K H A B D*Marker.num m*Marker.num (q+4) ≤ y)
    (poly : 2*sizeR batch * powN n b ≤ powN n m) :
    powN n b * addUp (s.filter fun ω =>
      batch.any (fun L => decide (t ≤ mag (raw L (word (bit ω))/n - raw L (word ref)/n)))) w ≤ 1 :=
  lemma8Polynomial cfg pos inv batch data hy hn ht threshold large poly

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
        weight n (along n h i b c).1 (along n h i b c).2) ≤ 31*(n:Int)) :=
  ⟨entry n, axes n, diagonalClass n hn⟩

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
      (1-δ)*(1-δ) * addUp ix (fun j => x j*x j) :=
  G2.Endpoint.contraction ix u hu p row col δ small lower x
end Targets
