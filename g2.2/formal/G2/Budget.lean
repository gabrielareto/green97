import G2.Chain
/- Finite entropy budget, last step of Lemma 7. A cell of mass q contributes
   q*r to the remainder. For the paper take r = q^(1/(d+1)), h = n^(-1/(d+1)).
   The logarithmic average estimate and the lower bound on solution counts
   remain inputs in the theorem fromChain below. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
namespace G2.Budget
variable {R I : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] {log : R → R}

theorem logMono (law : LogLaw log) {x y : R} (hx : 0 < x) (h : x ≤ y) :
    log x ≤ log y := by
  have hy : 0 < y := by grind
  have := pinLower law hy hx
  apply (mul_le_mul_iff_of_pos_left hy).mp
  grind

/-- K can be fixed independently of n and of the subfamily. -/
theorem cutoff (law : LogLaw log) {exp : R → R} (pos : ∀ x, 0 < exp x)
    (inv : ∀ x, log (exp x) = x) {C₀ : R} (hc : 0 < C₀) (C : R) :
    ∃ K : R, 0 < K ∧ 1 + 2*C ≤ log (K/C₀) := by
  refine ⟨C₀ * exp (1+2*C), mul_pos hc (pos _), ?_⟩
  rw [law.quot _ _ (mul_pos hc (pos _)) hc, logMul law hc (pos _), inv]
  grind

/-- High-mass cells pay for their own correction via relative entropy. -/
theorem high (law : LogLaw log) {n K C₀ q p : R}
    (hn : 0 < n) (hk : 0 < K) (hp : 0 < p)
    (cap : n*p ≤ C₀) (big : K ≤ n*q) :
    q * (log (K/C₀) - 1) ≤ info log q p := by
  have hq : 0 < q := by
    apply (mul_lt_mul_iff_of_pos_left hn).mp
    grind
  have h₀ : 0 < C₀ := lt_of_lt_of_le (mul_pos hn hp) cap
  have t : log (K/C₀) ≤ log (q/p) := by
    have l := logMono law hk big
    have u := logMono law (mul_pos hn hp) cap
    rw [logMul law hn hq] at l
    rw [logMul law hn hp] at u
    rw [law.quot _ _ hk h₀, law.quot _ _ hq hp]
    grind
  have := mul_le_mul_of_nonneg_left t (le_of_lt hq)
  unfold info
  grind

/-- The factor 2 keeps the overlap with the cell cost at most one half.
    An upper bound alone on r suffices, including at q = 0. -/
theorem oneCell (law : LogLaw log) {n K C₀ C q p r L h : R}
    (hn : 0 < n) (hk : 0 < K) (hc : 0 ≤ C) (hl : 0 ≤ L*h)
    (cut : 1 + 2*C ≤ log (K/C₀))
    (hq : 0 ≤ q) (hp : 0 < p) (cap : n*p ≤ C₀)
    (hr : r ≤ 1) (low : n*q ≤ K → r ≤ L*h) :
    2*C*(q*r) ≤ info log q p + 2*C*(q*(L*h)) := by
  have c : 0 ≤ 2*C := by grind
  by_cases small : n*q ≤ K
  · have := infoNonneg law hq (le_of_lt hp) (fun _ => hp)
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (low small) hq) c
    grind
  · have := high law hn hk hp cap (show K ≤ n*q by grind)
    have := mul_le_mul_of_nonneg_left cut hq
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr hq) c
    have := mul_nonneg c (mul_nonneg hq hl)
    grind

theorem absorb (law : LogLaw log) (cells : List I) (q p r : I → R)
    {n K C₀ C L h : R}
    (hn : 0 < n) (hk : 0 < K) (hc : 0 ≤ C) (hl : 0 ≤ L*h)
    (cut : 1 + 2*C ≤ log (K/C₀)) (total : addUp cells q = n)
    (bounds : ∀ e ∈ cells, 0 ≤ q e ∧ 0 < p e ∧ n*p e ≤ C₀ ∧
      r e ≤ 1 ∧ (n*q e ≤ K → r e ≤ L*h)) :
    2*C*addUp cells (fun e => q e*r e) ≤
      addUp cells (fun e => info log (q e) (p e)) + 2*C*L*(n*h) := by
  have sum := monoOn cells (f := fun e => 2*C*(q e*r e))
    (g := fun e => info log (q e) (p e) + 2*C*(q e*(L*h))) (by
      intro e he
      obtain ⟨hq,hp,cap,hr,lo⟩ := bounds e he
      exact oneCell law hn hk hc hl cut hq hp cap hr lo)
  rw [sumScale,sumPlus,sumScale,sumScaleR,total] at sum
  grind

def constant7 (A C L : R) := 2 * (A + C*L + 1)

theorem constantPos {A C L : R} (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : 0 ≤ L) :
    0 < constant7 A C L := by
  have := mul_nonneg hc hl
  unfold constant7
  grind

/-- Cost inequality with an explicit constant. Dq can also include costs
    from cells outside the support of q. The vanishing marginal contributes
    p to info and zero to the remainder. -/
theorem budget (law : LogLaw log) (cells : List I) (q p r : I → R)
    {n K C₀ A C L h τ Dq Ds Δ : R}
    (hn : 0 < n) (hk : 0 < K) (ha : 0 ≤ A) (hc : 0 ≤ C)
    (hl : 0 ≤ L) (hh : 0 ≤ h) (ht : 0 ≤ τ)
    (cut : 1 + 2*C ≤ log (K/C₀)) (total : addUp cells q = n)
    (bounds : ∀ e ∈ cells, 0 ≤ q e ∧ 0 < p e ∧ n*p e ≤ C₀ ∧
      r e ≤ 1 ∧ (n*q e ≤ K → r e ≤ L*h))
    (cost : addUp cells (fun e => info log (q e) (p e)) ≤ Dq)
    (other : 0 ≤ Ds + Δ)
    (entropy : Dq + Ds + Δ ≤ A*(n*h) + τ + C*addUp cells (fun e => q e*r e)) :
    Dq + Ds + Δ ≤ constant7 A C L * (n*h + τ) := by
  have := absorb law cells q p r hn hk hc (mul_nonneg hl hh) cut total bounds
  have := mul_nonneg (le_of_lt hn) hh
  have := mul_nonneg ha ht
  have := mul_nonneg (mul_nonneg hc hl) ht
  unfold constant7
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem cellsOnly (ys : List I) (cell : I → Bool) (f : I → R) :
    addUp ys (fun y => if cell y then f y else 0) = addUp (ys.filter cell) f := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    cases h : cell y <;> simp only [List.filter_cons,h,addUp,ih,↓reduceIte,Bool.false_eq_true]
    grind

variable {ys : List I} {w : I → R} {a : R}

theorem deltaNonneg (law : LogLaw log) (ha : 0 < a) (hw : ∀ y, 0 < w y)
    (s : Chain.Step ys w a) : 0 ≤ s.delta log := by
  apply szero_le
  intro y
  have pos : 0 ≤ w y/a := by
    apply (mul_le_mul_iff_of_pos_right ha).mp
    rw [clearDen _ ha]
    have := hw y
    grind
  exact mul_nonneg pos (klNonneg law s.states (s.P y) (s.Q y)
    (fun h => (s.nn y h).1) (fun h => (s.nn y h).2)
    (fun h hp => (s.bayes law ha hw y h hp).1) (s.norm y).1 (s.norm y).2)

/-- Insert the pointwise upper bound on the average log into the cell
    correction in equation (15). Only positive cell marginals are needed. -/
theorem correction (ha : 0 < a) (hw : ∀ y, 0 < w y)
    (steps : List (Chain.Step ys w a)) (cell : I → Bool) (t r : R → R)
    {b C n : R} (total : addUp (ys.filter cell) w = n)
    (avg : ∀ e ∈ ys.filter cell, addUp steps (fun s =>
      log (w e + (1-w e)*t s.j)) ≤ a*(-b + C*r (w e))) :
    addUp ys (fun e => if cell e then w e/a * addUp steps
      (fun s => log (w e + (1-w e)*t s.j)) else 0) ≤
      -(b*n) + C*addUp (ys.filter cell) (fun e => w e*r (w e)) := by
  rw [cellsOnly]
  have est := monoOn (ys.filter cell)
    (f := fun e => w e/a * addUp steps (fun s => log (w e + (1-w e)*t s.j)))
    (g := fun e => (-b)*w e + C*(w e*r (w e))) (by
      intro e he
      have pos : 0 ≤ w e/a := by
        apply (mul_le_mul_iff_of_pos_right ha).mp
        rw [clearDen _ ha]
        have := hw e
        grind
      apply le_trans (mul_le_mul_of_nonneg_left (avg e he) pos)
      calc
        _ = w e/a*a*(-b + C*r (w e)) := by grind
        _ ≤ _ := by rw [clearDen _ ha]; grind)
  rw [sumPlus,sumScale,sumScale,total] at est
  grind

/-- G2.2, Section 7. A weighted upper bound including the log count,
    with no counting lower bound and no permanent data. The factor 2
    clears the denominator of the retained cell cost. -/
theorem upperFromChain (law : LogLaw log) (ha : 0 < a) (hw : ∀ y, 0 < w y)
    (steps : List (Chain.Step ys w a)) (count : sizeR steps = a)
    (N : R) (positive : 0 < N) (flow : Chain.Flow (fun f => f N) steps)
    (cell : I → Bool) (t : R → R)
    (avail : ∀ s ∈ steps, ∀ y, s.ρ y =
       if cell y then w y + (1-w y)*t s.j else 1)
    (p : I → R) (r : R → R)
    {n K C₀ C L h Dq Ds z b : R}
    (hn : 0 < n) (hk : 0 < K) (hc : 0 ≤ C)
    (hl : 0 ≤ L*h)
    (cut : 1 + 2*C ≤ log (K/C₀)) (total : addUp (ys.filter cell) w = n)
    (bounds : ∀ e ∈ ys.filter cell, 0 < p e ∧ n*p e ≤ C₀ ∧
      r (w e) ≤ 1 ∧ (n*w e ≤ K → r (w e) ≤ L*h))
    (cost : addUp (ys.filter cell) (fun e => info log (w e) (p e)) ≤ Dq)
    (ref : addUp ys (fun y => -(w y * log (w y))) + Dq + Ds ≤ z)
    (avg : ∀ e ∈ ys.filter cell, addUp steps (fun s =>
      log (w e + (1-w e)*t s.j)) ≤ a*(-b + C*r (w e))) :
    2 * (log N + Ds + addUp steps (fun s => s.delta log)) + Dq ≤
      2 * (z - b*n + C*L*(n*h)) := by
  have := Chain.cells15 law ha hw steps count N positive flow cell t avail
  have := correction ha hw steps cell t r total avg
  have := absorb law (ys.filter cell) w p (fun e => r (w e)) hn hk hc hl
    cut total (fun e he => ⟨le_of_lt (hw e), bounds e he⟩)
  grind

/-- Lemma 7, conditional on the counting lower bound, reference entropy
    comparison and a pointwise average log estimate. The input z represents
    the negative sum of reference potentials, b is k-1. Missing cells and
    markers may contribute to Dq and Ds, even though the chain sums over
    positive support only. No entropy cost inequality is assumed. -/
theorem fromChain (law : LogLaw log) (ha : 0 < a) (hw : ∀ y, 0 < w y)
    (steps : List (Chain.Step ys w a)) (count : sizeR steps = a)
    (N : R) (positive : 0 < N) (flow : Chain.Flow (fun f => f N) steps)
    (cell : I → Bool) (t : R → R)
    (avail : ∀ s ∈ steps, ∀ y, s.ρ y =
       if cell y then w y + (1-w y)*t s.j else 1)
    (p : I → R) (r : R → R)
    {n K C₀ A C L h τ Dq Ds z b : R}
    (hn : 0 < n) (hk : 0 < K) (hA : 0 ≤ A) (hc : 0 ≤ C)
    (hl : 0 ≤ L) (hh : 0 ≤ h) (ht : 0 ≤ τ)
    (cut : 1 + 2*C ≤ log (K/C₀)) (total : addUp (ys.filter cell) w = n)
    (bounds : ∀ e ∈ ys.filter cell, 0 < p e ∧ n*p e ≤ C₀ ∧
      r (w e) ≤ 1 ∧ (n*w e ≤ K → r (w e) ≤ L*h))
    (cost : addUp (ys.filter cell) (fun e => info log (w e) (p e)) ≤ Dq)
    (ds : 0 ≤ Ds)
    (ref : addUp ys (fun y => -(w y * log (w y))) + Dq + Ds ≤ z)
    (lower : z - b*n - A*(n*h) - τ ≤ log N)
    (avg : ∀ e ∈ ys.filter cell, addUp steps (fun s =>
      log (w e + (1-w e)*t s.j)) ≤ a*(-b + C*r (w e))) :
    Dq + Ds + addUp steps (fun s => s.delta log) ≤ constant7 A C L * (n*h + τ) := by
  apply budget law (ys.filter cell) w p (fun e => r (w e)) hn hk hA hc hl hh ht
    cut total (fun e he => ⟨le_of_lt (hw e), bounds e he⟩) cost
  · have := szero_le steps (deltaNonneg law ha hw)
    grind
  · have := Chain.cells15 law ha hw steps count N positive flow cell t avail
    have := correction ha hw steps cell t r total avg
    grind

/-- Reference identity on positive support. The same missing mass u enters
    both balance equations since info(0,p) = p. -/
theorem reference (law : LogLaw log) (ys : List I) (w p : I → R)
    {Dq Ds u : R} (hw : ∀ y, 0 < w y) (hp : ∀ y, 0 < p y)
    (cost : Dq + Ds = addUp ys (fun y => info log (w y) (p y)) + u)
    (mass : addUp ys p + u = addUp ys w) :
    addUp ys (fun y => -(w y * log (w y))) + Dq + Ds =
      -addUp ys (fun y => w y * log (p y)) := by
  have eq : addUp ys (fun y => -(w y * log (w y)) + info log (w y) (p y)) =
      addUp ys (fun y => p y - w y - w y * log (p y)) := by
    apply sumEq
    intro y
    unfold info
    rw [law.quot _ _ (hw y) (hp y)]
    grind
  rw [sumPlus,sumMinus,sumMinus] at eq
  grind

/- Each label has total mass one. The entries of inc can in particular
    be the zero-one incidences of cells and markers. -/
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem potentials {J : Type} (ys : List I) (labels : List J)
    (w p : I → R) (inc : I → J → R) (z : J → R)
    (repr : ∀ y, log (p y) = addUp labels (fun i => inc y i*z i))
    (cover : ∀ i, addUp ys (fun y => w y * inc y i) = 1) :
    addUp ys (fun y => w y * log (p y)) = addUp labels z := by
  calc
    _ = addUp ys (fun y => addUp labels (fun i => w y * inc y i*z i)) := by
      apply sumEq
      intro y
      rw [repr y, ← sumScale]
      apply sumEq
      intro i
      grind
    _ = _ := by
      rw [swap]
      apply sumEq
      intro i
      rw [sumScaleR,cover]
      grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem powerProduct (x y : R) (k : Nat) :
    powN (x*y) k = powN x k * powN y k := by
  induction k with
  | zero => rw [powN,powN,powN]; grind
  | succ k ih => rw [powN,powN,powN,ih]; grind

theorem rootUpper {x B : R} {m : Nat} (hB : 1 ≤ B)
    (bound : powN x (m+1) ≤ B) : x ≤ B := by
  by_cases small : x ≤ 1
  · exact le_trans small hB
  have := mul_le_mul_of_nonneg_right (powOne (show 1 ≤ x by grind) m)
    (show 0 ≤ x by grind)
  rw [powN] at bound
  grind

/-- r = q^(1/(m+1)), y = n^(1/(m+1)), h = 1/y. This proves both
    hypotheses on the correction factor with L = 1+K. -/
theorem rootBounds {q r y n K h : R} {m : Nat}
    (hy : 0 < y) (hn : n = powN y (m+1)) (hh : h*y = 1)
    (hr : powN r (m+1) = q) (hq : q ≤ 1) (hk : 0 < K) :
    r ≤ 1 ∧ (n*q ≤ K → r ≤ (1+K)*h) := by
  refine ⟨rootUpper (m:=m) (by grind) (by rw [hr]; exact hq), ?_⟩
  intro small
  have bound : powN (r*y) (m+1) ≤ 1+K := by
    rw [powerProduct,hr,← hn]
    grind
  have := rootUpper (show 1 ≤ 1+K by grind) bound
  apply (mul_le_mul_iff_of_pos_right hy).mp
  calc
    _ ≤ 1+K := by assumption
    _ = (1+K)*(h*y) := by rw [hh]; grind
    _ = _ := by grind

/-- For d ≥ 1 use m = d-1. Thus the remainder A₀ log n may be charged
    with A = A₀*(m+2) in fromChain. -/
theorem logRemainder (law : LogLaw log) {y n h : R} {m : Nat}
    (hy : 1 ≤ y) (hn : n = powN y (m+2)) (hh : h*y = 1) :
    log n ≤ Marker.num (m+2) * (n*h) := by
  have py : 0 < y := by grind
  have eq : n*h = powN y m*y := by
    rw [hn,powN,powN]
    calc
      _ = powN y m*y*(h*y) := by grind
      _ = _ := by rw [hh]; grind
  have ly : log y ≤ n*h := by
    have := law.tangent y py
    have := mul_le_mul_of_nonneg_right (powOne hy m) (le_of_lt py)
    grind
  have l : log n = Marker.num (m+2)*log y := by rw [hn,logPow law py]
  rw [l]
  exact mul_le_mul_of_nonneg_left ly (Marker.num_nonneg _)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem splitCosts (ys : List I) (cell : I → Bool) (f : I → R) :
    addUp (ys.filter cell) f + addUp (ys.filter (fun e => !(cell e))) f =
      addUp ys f := by
  rw [← cellsOnly, ← cellsOnly, ← sumPlus]
  apply sumEq
  intro e
  cases cell e <;> simp only [Bool.not_false,Bool.not_true,↓reduceIte,
    Bool.false_eq_true] <;> grind

/-- Finite form with b = m+2 = k-1. The input uQ (resp. uS) is the
    reference mass of the omitted zero-marginal cells (resp. markers).
    The count lower bound and log average are separate analytic inputs.
    The fixed cutoff can be supplied by cutoff above. -/
theorem lemma7Scaled {J : Type} (law : LogLaw log) (ha : 0 < a) (hw : ∀ e, 0 < w e)
    (steps : List (Chain.Step ys w a)) (count : sizeR steps = a)
    (N : R) (positive : 0 < N) (flow : Chain.Flow (fun f => f N) steps)
    (cell : I → Bool) (t : R → R)
    (avail : ∀ s ∈ steps, ∀ e, s.ρ e =
       if cell e then w e + (1-w e)*t s.j else 1)
    (p : I → R) (hp : ∀ e, 0 < p e)
    (labels : List J) (z : J → R) (inc : I → J → R)
    (repr : ∀ e, log (p e) = addUp labels (fun i => inc e i*z i))
    (cover : ∀ i, addUp ys (fun e => w e * inc e i) = 1)
    {Dq Ds uQ uS : R} (hq : 0 ≤ uQ) (hs : 0 ≤ uS)
    (mass : addUp ys p + (uQ + uS) = addUp ys w)
    (dq : Dq = addUp (ys.filter cell) (fun e => info log (w e) (p e)) + uQ)
    (ds : Ds = addUp (ys.filter (fun e => !(cell e))) (fun e => info log (w e) (p e)) + uS)
    {n K C₀ A C h τ y : R} {m : Nat} (r : R → R)
    (hy : 1 ≤ y) (hn : n = powN y (m+2)) (hh : h*y = 1)
    (hA : 0 ≤ A) (hc : 0 ≤ C) (ht : 0 ≤ τ) (hk : 0 < K)
    (cut : 1 + 2*C ≤ log (K/C₀)) (total : addUp (ys.filter cell) w = n)
    (bounds : ∀ e ∈ ys.filter cell, w e ≤ 1 ∧ n*p e ≤ C₀ ∧ powN (r (w e)) (m+2) = w e)
    (lower : -addUp labels z - Marker.num (m+2)*n - A*(n*h) - τ ≤ log N)
    (avg : ∀ e ∈ ys.filter cell, addUp steps (fun s =>
      log (w e + (1-w e)*t s.j)) ≤ a*(-Marker.num (m+2) + C*r (w e))) :
    Dq + Ds + addUp steps (fun s => s.delta log) ≤
      constant7 A C (1+K) * (n*h + τ) := by
  have py : 0 < y := by grind
  have pn : 0 < n := hn.symm ▸ powPos py (m+2)
  have ph : 0 ≤ h := by
    apply (mul_le_mul_iff_of_pos_right py).mp
    grind
  apply fromChain law ha hw steps count N positive flow cell t avail p r
    (z := -addUp labels z) (b := Marker.num (m+2)) pn hk
    hA hc (by grind) ph ht cut total
  · intro e he
    obtain ⟨le,cap,pow⟩ := bounds e he
    exact ⟨hp e,cap,rootBounds (m:=m+1) py hn hh pow le hk⟩
  · grind
  · have := szero_le (ys.filter (fun e => !(cell e))) (fun e =>
      infoNonneg law (le_of_lt (hw e)) (le_of_lt (hp e)) (fun _ => hp e))
    grind
  · have cost : Dq + Ds = addUp ys (fun e => info log (w e) (p e)) + (uQ+uS) := by
      rw [dq,ds,← splitCosts ys cell]
      grind
    rw [reference law ys w p hw hp cost mass, potentials ys labels w p inc z repr cover]
    grind
  · exact lower
  · exact avg

/-- Variant with a counting error A log n. -/
theorem lemma7 {J : Type} (law : LogLaw log) (ha : 0 < a) (hw : ∀ e, 0 < w e)
    (steps : List (Chain.Step ys w a)) (count : sizeR steps = a)
    (N : R) (positive : 0 < N) (flow : Chain.Flow (fun f => f N) steps)
    (cell : I → Bool) (t : R → R)
    (avail : ∀ s ∈ steps, ∀ e, s.ρ e =
       if cell e then w e + (1-w e)*t s.j else 1)
    (p : I → R) (hp : ∀ e, 0 < p e)
    (labels : List J) (z : J → R) (inc : I → J → R)
    (repr : ∀ e, log (p e) = addUp labels (fun i => inc e i*z i))
    (cover : ∀ i, addUp ys (fun e => w e * inc e i) = 1)
    {Dq Ds uQ uS : R} (hq : 0 ≤ uQ) (hs : 0 ≤ uS)
    (mass : addUp ys p + (uQ + uS) = addUp ys w)
    (dq : Dq = addUp (ys.filter cell) (fun e => info log (w e) (p e)) + uQ)
    (ds : Ds = addUp (ys.filter (fun e => !(cell e))) (fun e => info log (w e) (p e)) + uS)
    {n K C₀ A C h τ y : R} {m : Nat} (r : R → R)
    (hy : 1 ≤ y) (hn : n = powN y (m+2)) (hh : h*y = 1)
    (hA : 0 ≤ A) (hc : 0 ≤ C) (ht : 0 ≤ τ) (hk : 0 < K)
    (cut : 1 + 2*C ≤ log (K/C₀)) (total : addUp (ys.filter cell) w = n)
    (bounds : ∀ e ∈ ys.filter cell, w e ≤ 1 ∧ n*p e ≤ C₀ ∧ powN (r (w e)) (m+2) = w e)
    (lower : -addUp labels z - Marker.num (m+2)*n - A*log n - τ ≤ log N)
    (avg : ∀ e ∈ ys.filter cell, addUp steps (fun s =>
      log (w e + (1-w e)*t s.j)) ≤ a*(-Marker.num (m+2) + C*r (w e))) :
    Dq + Ds + addUp steps (fun s => s.delta log) ≤
      constant7 (A*Marker.num (m+2)) C (1+K) * (n*h + τ) := by
  apply lemma7Scaled law ha hw steps count N positive flow cell t avail p hp
    labels z inc repr cover hq hs mass dq ds r hy hn hh
    (mul_nonneg hA (Marker.num_nonneg _)) hc ht hk cut total bounds _ avg
  have := mul_le_mul_of_nonneg_left (logRemainder law hy hn hh) hA
  grind

theorem subCost {J : Type} {xs : List J} {zs : List I} (index : J → I) (f : I → R)
    (sub : (xs.map index).Sublist zs) (nn : ∀ i, 0 ≤ f i) :
    addUp xs (fun j => f (index j)) ≤ addUp zs f := by
  have cmp {l u : List I} (s : l.Sublist u) : addUp l f ≤ addUp u f := by
    induction s with
    | slnil => rw [addUp]; grind
    | cons i _ ih => have := nn i; rw [addUp]; grind
    | cons_cons i _ ih => rw [addUp,addUp]; grind
  have eq : addUp xs (fun j => f (index j)) = addUp (xs.map index) f := by
    clear sub
    induction xs with
    | nil => rfl
    | cons j l ih => rw [List.map_cons,addUp,addUp,ih]
  rw [eq]
  exact cmp sub

/-- Feed the full bound to the middle-stage ledger. The stage indices must
    select a sublist of the actual steps. Matching the marker histories
    with those steps and selecting the stages remain separate obligations. -/
theorem ledger {Ω J : Type} (law : LogLaw log) (hw : ∀ e, 0 < w e)
    (steps : List (Chain.Step ys w a)) {Dq Ds B : R}
    (dq : 0 ≤ Dq) (ds : 0 ≤ Ds)
    (pay : Dq + Ds + addUp steps (fun s => s.delta log) ≤ B)
    (stages : List Nat) (atStage : Nat → Chain.Step ys w a)
    (sub : (stages.map atStage).Sublist steps) (rows : Nat → R) (g : Nat → J → R)
    (sol : List Ω) (prob : Ω → R) (bit : Ω → J → R) (ref : J → R)
    (idx : List J) (k : Nat)
    (ha : 2 ≤ a) (hk : 6 * Marker.num k ≤ a) (size : a ≤ 6 * sizeR stages)
    (fee : addUp idx (fun i => info log (joint sol prob bit [i]) (ref i)) ≤ Ds)
    (each : ∀ j ∈ stages, a ≤ 3*rows j ∧ rows j < a ∧
      addUp idx (g j) ≤ a*(atStage j).delta log ∧
      ∀ i ∈ idx, 0 ≤ g j i ∧ (0 < joint sol prob bit [i] →
        ∃ h : History sol prob bit i a (rows j),
          joint sol prob bit [i] * kl log h.states (h.dist true) (h.dist false) ≤ g j i)) :
    Ledger log sol prob bit ref idx k B := by
  have nn := deltaNonneg (ys:=ys) law (show 0 < a by grind) hw
  refine ⟨a,Ds,stages,fun j => (atStage j).delta log,rows,g,ha,hk,ds,size,?_,fee,
    fun j hj => ⟨nn (atStage j),each j hj⟩⟩
  have := subCost atStage (fun s => s.delta log) sub nn
  grind

end G2.Budget
