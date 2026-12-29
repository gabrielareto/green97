import Trace
import Contraction
import Bridge
import Geometry
import Centered
import Proxy
import Deletion
/- For the Left to Solve convention use integer differences before absolute
value. This lemma addresses the predicate, not the cardinality or limit. -/
set_option autoImplicit false
namespace C2
theorem absoluteTest {n : Nat} (σ : Fin n → Fin n) :
    (∀ i j : Fin n, i ≠ j →
      ((↑(σ i).val : Int) - (σ j).val).natAbs ≠ ((↑i.val : Int) - j.val).natAbs) ↔
    (Function.Injective (fun i => (↑(σ i).val : Int) - i.val) ∧
     Function.Injective (fun i => (↑(σ i).val : Int) + i.val)) := by
  constructor
  · intro h
    constructor <;> intro i j he <;> apply Classical.byContradiction <;>
      intro hn <;> have := h i j hn <;> dsimp only at he <;> omega
  · rintro ⟨hm,hp⟩ i j hn
    have d : (↑(σ i).val : Int) - i.val ≠ (↑(σ j).val : Int) - j.val :=
      fun h => hn (hm h)
    have s : (↑(σ i).val : Int) + i.val ≠ (↑(σ j).val : Int) + j.val :=
      fun h => hn (hp h)
    omega
end C2

/- A composite implication. The count, factorial and logarithm are parameters.
   ell = log 2, T = log(T_n/n!), q = log(Q_n/n!), f = log(F_n/n!).
   The determinant contribution on the right of gain is supplied by the
   matrix calculation. The finite scalar projection bound is discharged. -/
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
    ¬ ∃ c : R, 0 < c ∧ Bridge.tends (fun n => Q n / (fac n / c^n)) 1 := by
  let d : R := 1 / 60
  have hd : 60*d = 1 := by
    unfold d
    rw [Field.div_eq_mul_inv]
    have := Field.mul_inv_cancel (show (60:R) ≠ 0 by grind)
    grind
  have hp : 0 < d := by grind
  apply Bridge.excludesEquivalent Q fac T log hp pos product quotient power atOne _ cost up
  obtain ⟨i,hi⟩ := gain
  obtain ⟨j,hj⟩ := count d hp
  refine ⟨i+j,?_⟩
  intro n hn
  obtain ⟨r,b,hr,hb,lower⟩ := hi n (by omega)
  have := Geometry.projection r hr b hb
  have := hj n (by omega)
  grind
end C2
