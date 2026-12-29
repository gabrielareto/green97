import G2.Uniform
/- G2.1 equation (15). Histories and objects are restricted to positive
   marginal support. There may still be zeros in either conditional law.
   Counts flow forward as distributions, with no entropy identity assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
namespace G2.Chain
variable {R I : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] {log : R → R}

theorem ratio {p q w ρ x n j u m a : R}
    (hp : 0 < p) (hw : 0 < w) (_hr : 0 < ρ) (hn : 0 < n) (hj : 0 < j)
    (hm : 0 < m) (ha : 0 < a) (hq : 0 ≤ q) (hx : 0 ≤ x)
    (given : p*w = u*a) (branch : u*j*n = m*x) (available : q*j*ρ = m*a) :
    0 < q ∧ 0 < x ∧ p*(n*w) = q*(x*ρ) := by
  have pq : 0 < q := by
    have := mul_pos hm ha
    by_cases h : q = 0
    · rw [h] at available; grind
    · grind
  have pu : 0 < u := by
    apply (mul_lt_mul_iff_of_pos_right ha).mp
    have := mul_pos hp hw
    grind
  have px : 0 < x := by
    have := mul_pos (mul_pos pu hj) hn
    by_cases h : x = 0
    · rw [h] at branch; grind
    · grind
  refine ⟨pq,px,?_⟩
  have h : p*(n*w)*j = q*(x*ρ)*j := by
    calc
      _ = p*w*(j*n) := by grind
      _ = u*j*n*a := by rw [given]; grind
      _ = m*a*x := by rw [branch]; grind
      _ = _ := by rw [← available]; grind
  apply le_antisymm <;> apply (mul_le_mul_iff_of_pos_right hj).mp <;> grind

/-- At stage j, u is the joint law of (prefix,next object). The two
    conditional laws correspond to next and available. On an available
    history the second condition has probability one given the prefix. -/
structure Step (ys : List I) (w : I → R) (a : R) where
  mSize : Nat
  states : List (Fin mSize)
  j : R
  pending : 0 < j
  m : (Fin mSize) → R
  count : (Fin mSize) → R
  extend : I → (Fin mSize) → R
  u : I → (Fin mSize) → R
  P : I → (Fin mSize) → R
  Q : I → (Fin mSize) → R
  ρ : I → R
  avail : I → (Fin mSize) → Bool
  start : addUp states m = 1
  mass : ∀ h, 0 < m h
  counts : ∀ h, 0 < count h
  counts' : ∀ y h, 0 ≤ extend y h
  positive : ∀ y, 0 < ρ y
  nn : ∀ y h, 0 ≤ P y h ∧ 0 ≤ Q y h
  norm : ∀ y, addUp states (P y) = 1 ∧ addUp states (Q y) = 1
  total : ∀ h, addUp ys (fun y => u y h) = m h
  given : ∀ y h, P y h*w y = u y h*a
  branch : ∀ y h, u y h*j*count h = m h * extend y h
  possible : ∀ y h, 0 < P y h → avail y h = true
  available : ∀ y h, Q y h*j*ρ y = if avail y h then m h*a else 0

variable {ys : List I} {w : I → R} {a : R}
namespace Step
variable (s : Step ys w a)

def before (f : R → R) := addUp s.states (fun h => s.m h*f (s.count h))
def after (f : R → R) := addUp ys (fun y =>
  addUp s.states (fun h => s.u y h * f (s.extend y h)))
def delta (log : R → R) :=
  addUp ys (fun y => (w y/a)*kl log s.states (s.P y) (s.Q y))

theorem bayes (law : LogLaw log) (ha : 0 < a) (hw : ∀ y, 0 < w y)
    (y : I) (h : Fin s.mSize) (hp : 0 < s.P y h) :
    0 < s.Q y h ∧ log (s.P y h / s.Q y h) =
      (log (s.extend y h)-log (s.count h)) + (log (s.ρ y)-log (w y)) := by
  have v := s.available y h
  simp only [s.possible y h hp, ↓reduceIte] at v
  obtain ⟨hq,hx,e⟩ := ratio hp (hw y) (s.positive y) (s.counts h) s.pending
    (s.mass h) ha (s.nn y h).2 (s.counts' y h) (s.given y h) (s.branch y h) v
  have eq := congrArg log e
  rw [logMul law hp (mul_pos (s.counts h) (hw y)), logMul law (s.counts h) (hw y),
      logMul law hq (mul_pos hx (s.positive y)), logMul law hx (s.positive y)] at eq
  rw [law.quot _ _ hp hq]
  exact ⟨hq,by grind⟩

theorem atom (law : LogLaw log) (ha : 0 < a) (hw : ∀ y, 0 < w y)
    (y : I) (h : Fin s.mSize) :
    (w y/a) * (s.P y h * log (s.P y h / s.Q y h)) =
    (s.u y h * log (s.extend y h) - s.u y h * log (s.count h)) +
      s.P y h * ((w y/a) * (log (s.ρ y)-log (w y))) := by
  have eq : s.u y h = w y/a * s.P y h := by
    have v := s.given y h
    have u := clearDen (w y) ha
    have x : s.u y h*a = w y/a*s.P y h*a := by
      calc
        _ = _ := v.symm
        _ = w y/a*a*s.P y h := by rw [u]; grind
        _ = _ := by grind
    apply le_antisymm <;> apply (mul_le_mul_iff_of_pos_right ha).mp <;> grind
  by_cases hv : 0 < s.P y h
  · rw [(s.bayes law ha hw y h hv).2,eq]; grind
  · have := (s.nn y h).1
    have zero : s.P y h = 0 := by grind
    rw [eq,zero]; grind

theorem stage (law : LogLaw log) (ha : 0 < a) (hw : ∀ y, 0 < w y) :
    s.delta log = s.after log - s.before log +
      addUp ys (fun y => w y/a * (log (s.ρ y) - log (w y))) := by
  have r : s.before log = addUp ys (fun y =>
      addUp s.states (fun h => s.u y h * log (s.count h))) := by
    rw [swap]
    apply sumEq
    intro h
    rw [sumScaleR,s.total]
  rw [r]
  unfold delta after
  rw [← sumMinus, ← sumPlus]
  apply sumEq
  intro y
  unfold kl
  rw [← sumScale]
  calc
    _ = _ := sumEq s.states (s.atom law ha hw y)
    _ = _ := by rw [sumPlus,sumMinus,sumScaleR,(s.norm y).1]; grind

end Step
/-- The state invariant is equality of the distributions of completion
    counts, tested against every function. It involves no logarithms. -/
def Flow (initial : (R → R) → R) : List (Step ys w a) → Prop
  | [] => ∀ f, initial f = f 1
  | s::rest => (∀ f, initial f = s.before f) ∧ Flow s.after rest

theorem telescope (law : LogLaw log) (ha : 0 < a) (hw : ∀ y, 0 < w y)
    (steps : List (Step ys w a)) (start : (R → R) → R) (flow : Flow start steps) :
    start log + addUp steps (fun s => s.delta log) =
    addUp steps (fun s => addUp ys (fun y => w y/a * (log (s.ρ y) - log (w y)))) := by
  induction steps generalizing start with
  | nil =>
    have zero := logPow law ha 0
    rw [powN, Marker.num] at zero
    rw [Flow] at flow
    rw [addUp,addUp,flow log]; grind
  | cons s rest ih =>
    rw [Flow] at flow
    have tail := ih s.after flow.2
    rw [addUp,addUp,flow.1 log,s.stage law ha hw]
    grind

theorem splitObject (steps : List (Step ys w a)) (ha : 0 < a)
    (count : sizeR steps = a) (log : R → R) (y : I) :
    addUp steps (fun s => w y/a * (log (s.ρ y) - log (w y))) =
      -(w y * log (w y)) + w y/a * addUp steps (fun s => log (s.ρ y)) := by
  have v : addUp steps (fun _ => log (w y)) = log (w y)*a := by
    unfold sizeR at count
    rw [one_sum,count]
  rw [sumScale,sumMinus,v]
  have p := clearDen (w y) ha
  have h : w y/a * (log (w y)*a) = w y * log (w y) := by
    calc
      _ = w y/a*a * log (w y) := by grind
      _ = _ := by rw [p]
  grind

/-- Finite chain identity before setting ρ = 1 on markers and
    ρ = q + (1-q)tⱼ on cells. Only positive inclusion weights are listed. -/
theorem identity15 (law : LogLaw log) (ha : 0 < a) (hw : ∀ y, 0 < w y)
    (steps : List (Step ys w a)) (count : sizeR steps = a)
    (N : R) (_positive : 0 < N) (flow : Flow (fun f => f N) steps) :
    log N + addUp steps (fun s => s.delta log) =
      addUp ys (fun y => -(w y*log (w y))) +
      addUp ys (fun y => w y/a * addUp steps (fun s => log (s.ρ y))) := by
  have t := telescope law ha hw steps _ flow
  rw [swap] at t
  rw [t,← sumPlus]
  exact sumEq ys (splitObject steps ha count log)
/-- G2.1 (15), with the cell availability factors as inputs.
    The second sum is restricted to cells by its zero marker branch. -/
theorem cells15 (law : LogLaw log) (ha : 0 < a) (hw : ∀ y, 0 < w y)
    (steps : List (Step ys w a)) (count : sizeR steps = a)
    (N : R) (positive : 0 < N) (flow : Flow (fun f => f N) steps)
    (cell : I → Bool) (t : R → R)
    (avail : ∀ s ∈ steps, ∀ y, s.ρ y =
       if cell y then w y + (1-w y)*t s.j else 1) :
    log N + addUp steps (fun s => s.delta log) =
      addUp ys (fun y => -(w y * log (w y))) +
      addUp ys (fun y => if cell y then
        w y/a * addUp steps (fun s => log (w y + (1-w y)*t s.j)) else 0) := by
  rw [identity15 law ha hw steps count N positive flow]
  congr 1
  apply sumEq
  intro y
  have zero := logPow law ha 0
  rw [powN, Marker.num] at zero
  have z : log 1 = 0 := by grind
  have h : addUp steps (fun s => log (s.ρ y)) =
      addUp steps (fun s => if cell y then log (w y + (1-w y)*t s.j) else 0) := by
    clear count flow
    induction steps with
    | nil => rfl
    | cons s rest ih =>
      have u := ih (fun r hr => avail r (List.mem_cons_of_mem _ hr))
      rw [addUp,addUp,u,avail s (by simp)]
      split <;> first | rfl | rw [z]
  rw [h]
  cases hc : cell y <;> simp [sum_zero] <;> grind
end G2.Chain
