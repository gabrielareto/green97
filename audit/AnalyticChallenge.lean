/- Frozen comparison questions only. Intentional holes are excluded from proof imports.
   Adapted from C2 at ccdf9a42, including the cited local tests from Zihanbubu with Codex by ChatGPT via Codex.
   These regression targets share provenance with the proofs. -/
import Std

set_option autoImplicit false

section
open Std Lean.Grind Lean.Grind.OrderedRing
attribute [local instance] Semiring.natCast
namespace Dyadic
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
def Eventually (p : Nat → Prop) : Prop := ∃ N, ∀ n : Nat, N ≤ n → p n
def Upper (u b : Nat → R) : Prop :=
  ∀ c ε : R, 0 < c → 0 < ε →
    Eventually (fun n => c * (u n - b n) < ε * (n : R))
theorem obstruction {u b : Nat → R} {d e t : R}
    (ht : 0 ≤ t + e) (gap : t + e < d)
    (low : Eventually (fun n => d ≤ u n - b n))
    (cost : Eventually (fun n => b (2*n) - 2*b n ≤ e))
    (up : Upper u b) (N : Nat) :
    ∃ n : Nat, N ≤ n ∧ t < 2*u n - u (2*n) := by sorry
theorem noFit {u b : Nat → R} {d : R} (hd : 0 < d)
    (low : Eventually (fun n => d ≤ u n - b n))
    (cost : ∀ e : R, 0 < e → Eventually (fun n => b (2*n) - 2*b n ≤ e))
    (up : Upper u b) :
    ¬ ∃ a : Nat → R, (∀ n, a (2*n) = 2*a n) ∧
      ∀ ε : R, 0 < ε → Eventually (fun n => -ε ≤ u n-a n ∧ u n-a n ≤ ε) := by sorry
section Lift
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {K : Type} [Field K]
def flux (a : K) : List K → K
  | [] => 0
  | b :: rest => (b⁻¹ - 1) * (a - 2*b + rest.headD 1) + flux b rest
def energy (a : K) : List K → K
  | [] => (1-a)*(1-a)*a⁻¹
  | b :: rest => (b-a)*(b-a)*a⁻¹*b⁻¹ + energy b rest
theorem pairedSlacks (l : List K) (hl : ∀ b ∈ l, b ≠ 0) :
    flux 1 l = energy 1 l := by sorry
end Lift
end Dyadic
end

section
open Std Lean.Grind Lean.Grind.OrderedRing
attribute [local instance] Semiring.natCast
namespace Geometry
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
def sumTo (f : R → R) : Nat → R
  | 0 => 0
  | k+1 => sumTo f k + f k
def sixD (h : R) : R := h * (h+1) * (2*h+1)
def primitive (h : R) : R := h^2 * (h^2 - 1)
def gain (v b : R) (r : Nat) : R :=
  sumTo (fun j => 3 * (2*j+b+1)^2 / sixD (v+b+j)) r
theorem sixDSum (h : Nat) :
    sixD (h:R) = 6 * sumTo (fun j : R => (j+1)^2) h := by sorry
theorem massCost (r : Nat) (hr : 0 < r) (b : R) (hb : b=0 ∨ b=1) :
    2 * sumTo (fun j => sixD ((r:R)+b+j)) r ≤ 15 * ((r:R)*(r+b))^2 := by sorry
theorem projection (r : Nat) (hr : 0 < r) (b : R) (hb : b=0 ∨ b=1) :
    2 ≤ 5 * gain (r:R) b r := by sorry
end Geometry
end

section
open Std Lean.Grind Lean.Grind.OrderedRing
attribute [local instance] Semiring.natCast
namespace Bridge
open Dyadic
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
def localOne (u : Nat → R) (n : Nat) : R := u (2*n+1) - u (n+1) - u n
def localTwo (u : Nat → R) (n : Nat) : R :=
  u (2*n+1) - u (2*n) - (u (n+1) - u n)
theorem splitObstruction {u b : Nat → R} {d e t : R}
    (ht : 0 ≤ t + e) (gap : t + e < d)
    (low : Eventually (fun n => d ≤ u n - b n))
    (cost : Eventually (fun n => b (2*n) - 2*b n ≤ e))
    (up : Upper u b) (N : Nat) :
    ∃ n : Nat, N ≤ n ∧ (2 * localOne u n < -t ∨ t < 2 * localTwo u n) := by sorry
def tends (x : Nat → R) (v : R) : Prop :=
  ∀ ε : R, 0 < ε → Eventually (fun n => -ε ≤ x n - v ∧ x n - v ≤ ε)
theorem excludesEquivalent (Q f b : Nat → R) (log : R → R) {d : R}
    (hd : 0 < d)
    (pos : Eventually (fun n => 0 < Q n ∧ 0 < f n))
    (product : ∀ x y, 0 < x → 0 < y → log (x*y) = log x + log y)
    (quotient : ∀ x y, 0 < x → 0 < y → log (x/y) = log x - log y)
    (power : ∀ c : R, 0 < c → ∀ n : Nat, 0 < c^n)
    (atOne : ∀ x : Nat → R, tends x 1 → tends (fun n => log (x n)) 0)
    (low : Eventually (fun n => d ≤ log (Q n / f n) - b n))
    (cost : ∀ e : R, 0 < e → Eventually (fun n => b (2*n) - 2*b n ≤ e))
    (up : Upper (fun n => log (Q n / f n)) b) :
    ¬ ∃ c : R, 0 < c ∧ tends (fun n => Q n / (f n / c^n)) 1 := by sorry
end Bridge
end

section
namespace C2
theorem absoluteTest {n : Nat} (σ : Fin n → Fin n) :
    (∀ i j : Fin n, i ≠ j →
      ((↑(σ i).val : Int) - (σ j).val).natAbs ≠ ((↑i.val : Int) - j.val).natAbs) ↔
    (Function.Injective (fun i => (↑(σ i).val : Int) - i.val) ∧
     Function.Injective (fun i => (↑(σ i).val : Int) + i.val)) := by sorry
end C2
open Std Lean.Grind Lean.Grind.OrderedRing
attribute [local instance] Semiring.natCast
namespace C2
open Dyadic
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
theorem composite (Q fac T f : Nat → R) (log : R → R) (ell : R)
    (logTwo : 2 ≤ 3*ell)
    (pos : Eventually (fun n => 0 < Q n ∧ 0 < fac n))
    (product : ∀ x y, 0 < x → 0 < y → log (x*y) = log x + log y)
    (quotient : ∀ x y, 0 < x → 0 < y → log (x/y) = log x - log y)
    (power : ∀ c : R, 0 < c → ∀ n : Nat, 0 < c^n)
    (atOne : ∀ x : Nat → R, Bridge.tends x 1 → Bridge.tends (fun n => log (x n)) 0)
    (gain : Eventually (fun n => ∃ r : Nat, ∃ b : R, 0 < r ∧ (b=0 ∨ b=1) ∧
      2*(f n - T n) ≥ ell - 1 + Geometry.gain (r:R) b r))
    (count : ∀ ε : R, 0 < ε → Eventually (fun n => f n - ε ≤ log (Q n / fac n)))
    (cost : ∀ e : R, 0 < e → Eventually (fun n => T (2*n) - 2*T n ≤ e))
    (up : Upper (fun n => log (Q n / fac n)) T) :
    ¬ ∃ c : R, 0 < c ∧ Bridge.tends (fun n => Q n / (fac n / c^n)) 1 := by sorry
end C2
end
