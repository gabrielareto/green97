module

public import Std

@[expose] public section

/- Frozen comparison questions only. Intentional holes are excluded from proof imports.
   Adapted from C2 at ccdf9a42, including the cited local tests from Zihanbubu with Codex by ChatGPT via Codex.
   These regression targets share provenance with the proofs. -/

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

/- Frozen comparison questions only. Intentional holes are excluded from proof imports.
   Adapted from C2 at ccdf9a42, including the cited local tests from Zihanbubu with Codex by ChatGPT via Codex.
   These regression targets share provenance with the proofs. -/

set_option autoImplicit false

section
open Std Lean.Grind
attribute [local instance] Semiring.natCast
namespace Deletion
abbrev Cell := Int × Int
inductive Side where
  | row | col | diff | add
  deriving DecidableEq
open Side
def coord (b : Cell) : Side → Int
  | row => b.1
  | col => b.2
  | diff => b.1 - b.2
  | add => b.1 + b.2
theorem pairUnique {i j : Side} (hne : i ≠ j) {b e : Cell}
    (hi : coord b i = coord e i) (hj : coord b j = coord e j) : b = e := by sorry
inductive Contact where
  | miss | one (i : Side) | self
  deriving DecidableEq
def contact (b e : Cell) : Contact :=
  if b = e then .self
  else if coord b row = coord e row then .one row
  else if coord b col = coord e col then .one col
  else if coord b diff = coord e diff then .one diff
  else if coord b add = coord e add then .one add
  else .miss
def hit (k : Contact) (i : Side) : Bool :=
  match k with
  | .miss => false
  | .one j => decide (i = j)
  | .self => true
theorem hit_iff (b e : Cell) (i : Side) :
    hit (contact b e) i = true ↔ coord b i = coord e i := by sorry
def sides : List Side := [row,col,diff,add]
def survivingPairs (k : Contact) : List (Side × Side) :=
  (sides.flatMap fun i => sides.map fun j => (i,j)).filter
    (fun ij => decide (ij.1 ≠ ij.2) && !hit k ij.1 && !hit k ij.2)
theorem six (i : Side) : (survivingPairs (.one i)).length = 6 := by sorry
variable {R : Type} [Field R]
def total {α : Type} (f : α → R) : List α → R
  | [] => 0
  | a :: xs => f a + total f xs
def lab (k : Contact) (v : R) (i : Side) : R := if hit k i then v else 0
def four (k : Contact) (v : R) : R :=
  lab k v row + lab k v col + lab k v diff + lab k v add
def same (k : Contact) (v : R) : R := if k = .self then v else 0
def lost (k : Contact) (v : R) : R := if k = .miss then 0 else v
def keepPairLoss (k : Contact) (v : R) (i j : Side) : R :=
  if hit k i || hit k j then 0 else lost k v
def lostNorm (k : Contact) (p : R) : R :=
  if k = .miss then 0 else total (fun _ => (-p)*(-p)) (survivingPairs k)
def linearChange (k : Contact) (q : R) (i j : Side) : R :=
  (if k = .miss then q else 0) - keepPairLoss k 1 i j
theorem proxyError (k : Contact) (a : R) {i j : Side} (hne : i ≠ j) :
    (lab k (1:R) i + lab k (1:R) j - a) - linearChange k (four k 1-a) i j =
      lost k (four k 1-a) - 2*same k 1 := by sorry
def own (w : Cell → R) (b : Cell) (es : List Cell) : R :=
  total (fun e => same (contact b e) (w e)) es
def load (w : Cell → R) (b : Cell) (i : Side) (es : List Cell) : R :=
  total (fun e => lab (contact b e) (w e) i) es
def U (w : Cell → R) (b : Cell) (es : List Cell) : R :=
  total (fun e => four (contact b e) (w e)) es
theorem massRemoved (w : Cell → R) (b : Cell) (es : List Cell)
    (nd : es.Nodup) (hb : b ∈ es) :
    total (fun e => lost (contact b e) (w e)) es = U w b es - 3*w b := by sorry
theorem pairMass (w : Cell → R) (b : Cell) (es : List Cell)
    (nd : es.Nodup) (hb : b ∈ es) {i j : Side} (hne : i ≠ j) :
    total (fun e => keepPairLoss (contact b e) (w e) i j) es =
      U w b es - load w b i es - load w b j es - 2*w b := by sorry
def sq (w : Cell → R) (b : Cell) : R := w b * w b
def lossTrace (w : Cell → R) (es : List Cell) (e : Cell) : R :=
  total (fun b => lostNorm (contact b e) (w b)) es
theorem squareAt (w : Cell → R) (e : Cell) (es : List Cell)
    (nd : es.Nodup) (he : e ∈ es) :
    lossTrace w es e = 6 * (U (sq w) e es - 4 * sq w e) := by sorry
theorem squareAverage (w : Cell → R) (es : List Cell) (nd : es.Nodup) :
    total (fun e => w e * lossTrace w es e) es =
      6 * total (fun b => sq w b * U w b es) es -
      24 * total (fun b => sq w b * w b) es := by sorry
end Deletion
end

/- Frozen comparison questions only. Intentional holes are excluded from proof imports.
   Adapted from C2 at ccdf9a42, including the cited local tests from Zihanbubu with Codex by ChatGPT via Codex.
   These regression targets share provenance with the proofs. -/

set_option autoImplicit false

section
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
namespace C2
variable {R I J : Type} [Field R]
def addUp (s : List I) (f : I → R) : R := match s with
  | [] => 0
  | i :: t => f i + addUp t f
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
end C2
end

section
open Std Lean.Grind Lean.Grind.OrderedRing
namespace C2
variable {K I : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]
def Between (x b : K) : Prop := -b ≤ x ∧ x ≤ b
def errLinear (p t u q v : K) := t*(u-p*q+2*v)
def errMass (p u q v : K) := 2*p*(u-p*q)+u*u+3*p*v
def errSquare (p u v : K) := 12*u*u-24*p*v
theorem proxySubtract (p u l q t v z : K) :
    (u*t-l*z) - (p*q*t-l*z-2*v*t) = errLinear p t u q v ∧
    (2*p*u+u*u-p*l) - (2*p*p*q-p*(l+3*v)) = errMass p u q v ∧
    (12*u*u+6*p*(l-v)) - 6*p*(l+3*v) = errSquare p u v := by sorry
theorem proxyBounds (s : List I) (p u l q t v : I → K) (m r : K)
    (hr : 0 ≤ r) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ r) (hv : ∀ i, 0 ≤ v i)
    (ht : ∀ i, Between (t i) r) (hq : ∀ i, Between (q i) r)
    (hm : addUp s p = m) (hloss : addUp s l ≤ 4) (hpivot : addUp s v ≤ r)
    (cells : ∀ i, (l i = 0 ∧ Between (u i) (p i*r) ∧
                    Between (u i-p i*q i) (p i*r*r)) ∨
                  (l i = p i ∧ u i = 0)) :
    Between (addUp s (fun i => errLinear (p i) (t i) (u i) (q i) (v i)))
        (m*r*r*r+6*r*r) ∧
    Between (addUp s (fun i => errMass (p i) (u i) (q i) (v i)))
        (3*m*r*r*r+11*r*r) ∧
    Between (addUp s (fun i => errSquare (p i) (u i) (v i)))
        (12*m*r*r*r+24*r*r) := by sorry
end C2
end

section
open Std Lean.Grind Lean.Grind.OrderedRing
namespace C2
variable {K I : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]
def doubleSum (s : List I) (f : I → I → K) :=
  addUp s (fun i => addUp s (f i))
def oneTrace (s : List I) (A W : I → I → K) :=
  doubleSum s (fun i j => A i j * addUp s (fun k => A j k * W k i))
def twoTrace (s : List I) (A W : I → I → K) :=
  doubleSum s (fun i j => A i j *
    doubleSum s (fun k l => A k l * (W j k * W l i)))
theorem quadraticTrace (s : List I) (A W M : I → I → K) (w l L : K)
    (hw : 0 ≤ w) (a : ∀ i j, Between (A i j) (M i j))
    (b : ∀ i j, Between (W i j) w)
    (tot : doubleSum s M = L) (row : ∀ j, addUp s (M j) ≤ l) :
    Between (2 * oneTrace s A W + twoTrace s A W)
      (2*w*L*l + w*w*L*L) := by sorry
end C2
end

section
open Std Lean.Grind Lean.Grind.OrderedRing
namespace C2
variable {K E I : Type} [Field K]
def avg (cells : List E) (p f : E → K) : K :=
  addUp cells (fun e => p e * f e)
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
theorem response (s : List E) (axes : List I) (p : E → K) (a : E → E → K)
    (r : I → E → K) (two : ∀ e, addUp axes (fun i => r i e) = 2)
    (eqs : ∀ b i, avg s p (fun e => r i e * a b e) = r i b) (b : E) :
    avg s p (a b) = 1 := by sorry
def centered (s : List E) (p B : E → K) (a : E → E → K) (e : E) : K :=
  addUp s (fun b => p b * B b * a b e) - B e
theorem meanZero (s : List E) (p B : E → K) (a : E → E → K)
    (mass : ∀ b, avg s p (a b) = 1) :
    avg s p (centered s p B a) = 0 := by sorry
theorem combine (s : List E) (p t : E → K) (a h : E → E → K) (e : E)
    (T G S C rt rg rs : K)
    (tEq : 2*T = -(6*p e + t e) - C + rt)
    (gEq : G = -C - addUp s (fun b => p b*t b*a b e)
                   - 3*addUp s (fun b => p b*p b*h b e) + rg)
    (sEq : S = addUp s (fun b => p b*p b*(h b e - 2*a b e)) + rs) :
    2*T - G - 3*S =
      centered s p (fun b => 6*p b + t b) a e + rt - rg - 3*rs := by sorry
theorem localDrift (s : List E) (axes : List I) (r : I → E → K)
    (p t T G S C rt rg rs : E → K) (a h : E → E → K) (m R : K)
    (two : ∀ e, addUp axes (fun i => r i e) = 2)
    (eqs : ∀ b i, avg s p (fun e => r i e * a b e) = r i b)
    (hp : ∀ e, 0 ≤ p e) (hm : addUp s p = m)
    (tEq : ∀ e, 2*T e = -(6*p e + t e) - C e + rt e)
    (gEq : ∀ e, G e = -C e - addUp s (fun b => p b*t b*a b e)
                   - 3*addUp s (fun b => p b*p b*h b e) + rg e)
    (sEq : ∀ e, S e = addUp s (fun b => p b*p b*(h b e - 2*a b e)) + rs e)
    (small : ∀ e, (-R ≤ rt e ∧ rt e ≤ R) ∧ (-R ≤ rg e ∧ rg e ≤ R) ∧
                   (-R ≤ rs e ∧ rs e ≤ R)) :
    let d := fun e => 2*T e - G e - 3*S e;
    -(m*(5*R)) ≤ avg s p d ∧ avg s p d ≤ m*(5*R) := by sorry
end C2
end

section
open Std Lean.Grind
namespace C2
variable {K E I : Type} [Field K]
def incidenceJ (cells : List E) (p : E → K) (mask : E → I → I → K) (i j : I) :=
  addUp cells (fun b => p b * mask b i j)
def inversePairs (labels : List I) (H : I → I → K) (mask : E → I → I → K) (b : E) :=
  addUp labels (fun i => addUp labels (fun j => H i j * mask b j i))
def proxyMatrix (cells : List E) (p : E → K) (mask : E → I → I → K)
    (r : I → K) (a : E → K) (i j : I) :=
  addUp cells (fun b => p b * mask b i j * (r i + r j - a b))
theorem contraction (cells : List E) (labels : List I) (p : E → K)
    (mask : E → I → I → K) (H : I → I → K) (r c : I → K) (a : E → K)
    (hs : ∀ i j, H i j = H j i)
    (ms : ∀ b i j, mask b i j = mask b j i)
    (diagonal : ∀ i, addUp labels (fun j => H i j * incidenceJ cells p mask j i) = -c i) :
    addUp labels (fun i => addUp labels
        (fun j => H i j * proxyMatrix cells p mask r a j i)) =
      -2 * addUp labels (fun i => r i * c i) -
      addUp cells (fun b => p b * inversePairs labels H mask b * a b) := by sorry
end C2
end
