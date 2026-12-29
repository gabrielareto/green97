import G2.Chain
import G2.Uniform
import G2.Queens
namespace G2.Marker.Example
set_option autoImplicit false
set_option maxHeartbeats 1000000
abbrev A := Option Bool
abbrev H := Option Bool × Bool

def other (x : A) (b : Bool) : A := match x with
  | none => some b
  | some i => if b then none else some (!i)

def tr (i j k : A) := if k = i then j else if k = j then i else k

def swapper (i j : A) (h : H) : H :=
  (tr i j h.1, decide (tr i j (other h.1 h.2) = other (tr i j h.1) true))

def seen (h : H) (i : A) : Rat := if i=h.1 then 1 else 0
def nxt (h : H) (i : A) : Rat := if i=other h.1 h.2 then 1 else 0

def orders : List H :=
  [(none,false),(none,true),(some false,false),(some false,true),(some true,false),(some true,true)]
def base : Stage Bool H (3 : Rat) 1 where
  pop := [false,true]
  hist := orders
  mass := fun _ => 1/6
  earlier := seen
  next := nxt
  once := by decide +kernel
  full := by intro i; cases i <;> decide +kernel
  size := by decide +kernel
  norm := by decide +kernel
  nonneg := by intros; decide +kernel
  earlyBit := by intros; unfold seen; split <;> simp
  nextBit := by intros; unfold nxt; split <;> simp
  apart := by
    rintro ⟨(_|z),b⟩ (_|y) <;> cases b <;> try cases z
    all_goals try cases y
    all_goals decide +kernel
  earlyCount := by
    rintro ⟨(_|z),b⟩ <;> cases b <;> try cases z
    all_goals decide +kernel
  nextCount := by
    rintro ⟨(_|z),b⟩ <;> cases b <;> try cases z
    all_goals decide +kernel
  symm := by
    intro i j
    refine ⟨swapper i j, ?_, ?_⟩
    · cases i <;> cases j <;> repeat' first | (rename_i b; cases b) | decide +kernel
    · rintro ⟨o,b⟩
      refine ⟨rfl,?_,?_,?_⟩
      · cases i <;> cases j <;> cases o <;> cases b <;> repeat' first | (rename_i c; cases c) | decide +kernel
      · cases i <;> cases j <;> cases o <;> cases b <;> repeat' first | (rename_i c; cases c) | decide +kernel
      · intro k
        cases i <;> cases j <;> cases o <;> cases b <;> cases k <;>
          repeat' first | (rename_i c; cases c) | decide +kernel

def p (m : Bool) : Rat := Stage.condEvent [false,true] (fun _ => 1/2)
  (fun w (_ : Bool) => if w then 1 else 0) (fun _ => base) (fun _ i => i) false [true] m
theorem test : p true = 1/2 ∧ p false = 1/4 := by decide +kernel

end G2.Marker.Example

namespace G2.Example
open G2 Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
-- Include a strict support zero and a simultaneous zero.
def pT (i : Nat) : R := if i=1 then 1 else 0
def qT (i : Nat) : R := if i=0 then 1 else 0
def eT (i : Nat) : Bool := i == 0
def mix (u : R) (i : Nat) : R := u * pT i + (1-u) * qT i
theorem supportTest (log : R → R) (law : LogLaw log) (u : R) (hu : 0 < u) (hv : u < 1) :
    (event [0,1,2] pT eT - event [0,1,2] (mix u) eT)*
    (event [0,1,2] pT eT - event [0,1,2] (mix u) eT)
      ≤ kl log [0,1,2] pT (mix u) := by
  apply eventKL law
  · intro i; unfold pT; split <;> grind
  · intro i; unfold mix pT qT; split <;> split <;> grind
  · intro i; unfold mix pT qT; split <;> split <;> grind
  · simp [addUp,pT]; grind
  · simp [addUp,mix,pT,qT]; grind

theorem zeroProbe (log : R → R) (k : Nat) (B : R) :
    Probe log (fun _ : List Bool => 0) true k B 0 := by
  constructor <;> grind

/-- All two outcomes have deviation 1/2 from the target. Repetition violates
    the uniform occurrence condition even though every term has width one. -/
def repeated : List (Rat × List Bool) := [(1,[true]),(1,[true]),(1,[true]),(1,[true])]
theorem repeatedCheck :
    occ repeated true = 4 ∧
    tailMass [false,true] (fun _ => (1:Rat)/2)
      (fun x => observe 4 repeated (fun _ => if x then 1 else 0) -
        observe 4 repeated (fun _ => 1/2)) (1/2) = 1 := by
  decide +kernel

/-- A zero marker needs no history law. This is a genuine normalized
    outcome space with a single absent marker, not a null outcome space. -/
theorem zeroFamily (log : R → R) (law : LogLaw log) :
    OnFamilies log [()] (fun _ => (1:R)) (fun _ (_ : Bool) => 0)
      (fun _ => 1) [true] 1 1 1 1 := by
  intro E
  dsimp only
  intro hp
  have he : E () = true := by
    cases hv : E ()
    · simp [hv,addUp] at hp; grind
    · rfl
  have hu : [()].filter E = [()] := by simp [he]
  rw [hu]
  have log1 : log 1 = 0 := by
    have := logMul law (show (0:R)<1 by grind) (show (0:R)<1 by grind)
    rw [show (1:R)*1=1 by grind] at this; grind
  have vac : joint [()] (norm (fun _ => (1:R)) (addUp [()] (fun _ => (1:R))))
        (fun _ (_ : Bool) => 0) [true] = 0 := by simp only [joint,addUp,word]; grind
  refine ⟨6,1,[3],fun _ => 0,fun _ => 3,fun _ _ => 0,by grind, ?_, by grind, ?_, ?_, ?_, ?_⟩
  · simp only [Marker.num]; grind
  · simp only [sizeR,addUp]; grind
  · simp only [addUp]; rw [show (1:R)+0=1 by grind,log1]; grind
  · rw [addUp, vac]; simp only [addUp,info]; grind
  · intro j _
    refine ⟨by grind,by grind,by grind,by simp only [addUp]; grind,?_⟩
    intro i hi
    have : i = true := by simpa using hi
    subst i
    rw [vac]; grind
end G2.Example

namespace G2.Chain.Example
/-- One step, two completions with equal weight. Only counts and the
    distributional invariant are tested here. No logarithms on rationals. -/
def two : Step [false,true] (fun _ => (1:Rat)/2) 1 where
  mSize := 1
  states := [0]
  j := 1
  pending := by decide +kernel
  m := fun _ => 1
  count := fun _ => 2
  extend := fun _ _ => 1
  u := fun _ _ => 1/2
  P := fun _ _ => 1
  Q := fun _ _ => 1
  ρ := fun _ => 1
  avail := fun _ _ => true
  start := by decide +kernel
  mass := by intros; decide +kernel
  counts := by intros; decide +kernel
  counts' := by intros; decide +kernel
  positive := by intros; decide +kernel
  nn := by intros; decide +kernel
  norm := by intros; decide +kernel
  total := by intro h; simp only [addUp]; decide +kernel
  given := by intros; decide +kernel
  branch := by intros; decide +kernel
  possible := by intros; rfl
  available := by intros; decide +kernel

theorem twoFlow : Flow (fun f => f 2) [two] := by
  rw [Flow,Flow]
  constructor
  · intro f; simp [Step.before,two,addUp] <;> grind
  · intro f
    simp [Step.after,two,addUp]
    have w : (1:Rat)/2+1/2=1 := by decide +kernel
    grind
end G2.Chain.Example
