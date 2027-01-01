/- Frozen comparison questions only. Intentional holes are excluded from proof imports.
   Adapted from C2 at ccdf9a42, including the cited local tests from Zihanbubu with Codex by ChatGPT via Codex.
   These regression targets share provenance with the proofs. -/
import Std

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
