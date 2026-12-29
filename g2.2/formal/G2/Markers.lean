import G2.Lists

/- Exchangeable prefix sampling in G2.1, Lemma 8.
   Conditional on one fixed owner being next, or still pending, r earlier
   objects are selected among a-1 others. The two samples need not coincide.
   Their only symmetry input is the transposition property in Sample. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
namespace G2.Marker

variable {R I O H Ω : Type} [Field R]

/-- Cast of a small cardinal into the coefficient field. -/
def num : Nat → R
  | 0 => 0
  | k+1 => num k + 1

/-- Ratio of falling factorials (r)_k / (a-1)_k. -/
def factor (a r : R) : Nat → R
  | 0 => 1
  | k+1 => ((r-num k)/(a-1-num k)) * factor a r k

theorem fixed (l : List O) (x : R) :
    addUp l (fun _ => x) = num l.length * x := by
  induction l with
  | nil => simp only [addUp, List.length_nil, num]; grind
  | cons i u ih => simp only [addUp, List.length_cons, num, ih]; grind

theorem reorder {l m : List H} (f : H → R) (perm : l.Perm m) :
    addUp l f = addUp m f := by
  induction perm with
  | nil => rfl
  | cons a _ ih => simp only [addUp, ih]
  | swap _ _ _ => simp only [addUp]; grind
  | trans _ _ h1 h2 => exact h1.trans h2

theorem mapped (l : List H) (σ : H → H) (f : H → R) :
    addUp (l.map σ) f = addUp l (fun h => f (σ h)) := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [addUp, List.map_cons, ih]

theorem sameWord {f g : O → R} (d : List O) (eq : ∀ i, i ∈ d → f i = g i) :
    word f d = word g d := by
  induction d with
  | nil => rfl
  | cons i l ih =>
    rw [word, word, eq i (by simp), ih (fun j hj => eq j (by simp [hj]))]

theorem oneWord {f : O → R} {d : List O} (h : word f d ≠ 0) : ∀ i, i ∈ d → f i ≠ 0 := by
  induction d with
  | nil => simp
  | cons u d ih =>
    rw [word] at h
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · intro he; rw [he] at h; grind
    · apply ih _ _ hi
      intro he; rw [he] at h; grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- A finite law of exposed subsets of the a-1 non-owner slots. Each
    transposition is implemented by reindexing histories without changing
    their sampling weights. Neither marginal of a marker test is assumed. -/
structure Sample (O H : Type) (a r : R) where
  pop : List O
  hist : List H
  mass : H → R
  seen : H → O → R
  once : pop.Nodup
  full : ∀ i, i ∈ pop
  size : num pop.length = a-1
  norm : addUp hist mass = 1
  nonneg : ∀ h, 0 ≤ mass h
  bit : ∀ h i, seen h i = 0 ∨ seen h i = 1
  count : ∀ h, mass h ≠ 0 → addUp pop (seen h) = r
  symm : ∀ i j, ∃ σ : H → H, (hist.map σ).Perm hist ∧
    ∀ h, mass (σ h) = mass h ∧ seen (σ h) i = seen h j ∧
      ∀ k, k ≠ i → k ≠ j → seen (σ h) k = seen h k

variable {a r : R}

def Sample.all (s : Sample O H a r) (d : List O) : R := joint s.hist s.mass s.seen d

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem exchange (s : Sample O H a r) (d : List O) (i j : O)
    (hi : i ∉ d) (hj : j ∉ d) : s.all (i :: d) = s.all (j :: d) := by
  obtain ⟨σ, hp, hs⟩ := s.symm i j
  unfold Sample.all joint
  rw [← reorder (fun h => s.mass h * word (s.seen h) (i :: d)) hp, mapped]
  apply sumEq
  intro h
  have hw : word (s.seen (σ h)) d = word (s.seen h) d := by
    apply sameWord
    intro k hk
    exact (hs h).2.2 k (fun e => hi (e ▸ hk)) (fun e => hj (e ▸ hk))
  simp only [word, (hs h).1, (hs h).2.1, hw]

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem already (s : Sample O H a r) (d : List O) (i : O) (hi : i ∈ d) :
    s.all (i :: d) = s.all d := by
  unfold Sample.all joint
  apply sumEq
  intro h
  rw [word]
  by_cases he : word (s.seen h) d = 0
  · rw [he]; grind
  · have hb := (s.bit h i).resolve_left (oneWord he i hi)
    rw [hb]; grind

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem extensions (s : Sample O H a r) (d : List O) :
    addUp s.pop (fun i => s.all (i :: d)) = r * s.all d := by
  unfold Sample.all joint
  rw [swap s.pop s.hist (fun i h => s.mass h * word (s.seen h) (i :: d)), ← sumScale]
  apply sumEq
  intro h
  calc
    _ = addUp s.pop (fun i => (s.mass h * word (s.seen h) d) * s.seen h i) := by
      apply sumEq
      intro i
      rw [word]; grind
    _ = _ := by
      rw [sumScale]
      by_cases he : s.mass h = 0
      · rw [he]; grind
      · rw [s.count h he]; grind

variable [DecidableEq O]

theorem single (pop : List O) (x : O) (p : R) (hn : pop.Nodup) :
    addUp pop (fun i => if i = x then p else 0) = if x ∈ pop then p else 0 := by
  induction pop with
  | nil => simp [addUp]
  | cons i u ih =>
    obtain ⟨ha,hb⟩ := List.nodup_cons.mp hn
    simp only [addUp, ih hb, List.mem_cons]
    grind

theorem casesSum (s : Sample O H a r) (p q : R) (d : List O) (hd : d.Nodup) :
    addUp s.pop (fun i => if i ∈ d then p else q) =
      num d.length * (p-q) + (a-1)*q := by
  induction d with
  | nil =>
    simp only [List.not_mem_nil, ite_false, fixed, s.size, List.length_nil, num]
    grind
  | cons x u ih =>
    obtain ⟨ha,hb⟩ := List.nodup_cons.mp hd
    calc
      _ = addUp s.pop (fun i => (if i = x then p-q else 0) + (if i ∈ u then p else q)) := by
        apply sumEq
        intro i
        simp only [List.mem_cons]
        grind
      _ = _ := by
        rw [sumPlus, single _ x _ s.once, ih hb, List.length_cons, num]
        have := s.full x
        grind

theorem num_nonneg (k : Nat) : 0 ≤ (num k : R) := by
  induction k with
  | zero => rw [num]; grind
  | succ k ih => rw [num]; grind

theorem num_le {k l : Nat} (h : k ≤ l) : (num k : R) ≤ num l := by
  induction l with
  | zero =>
    have : k = 0 := by omega
    rw [this]; grind
  | succ l ih =>
    by_cases h' : k ≤ l
    · have := ih h'; change (num k : R) ≤ num l + 1; grind
    · have : k = l+1 := by omega
      rw [this]; grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem clear_right (x y : R) (hy : y ≠ 0) : x / y * y = x := by
  rw [Field.div_eq_mul_inv]
  calc
    _ = x * (y * y⁻¹) := by grind
    _ = x := by rw [Field.mul_inv_cancel hy]; grind

/-- Count extensions once over histories and once over all non-owner slots. -/
theorem one_more (s : Sample O H a r) (d : List O) (x : O) (hx : x ∉ d)
    (hd : d.Nodup) :
    (a-1-num d.length) * s.all (x :: d) = (r - num d.length) * s.all d := by
  have split : addUp s.pop (fun i => s.all (i :: d)) =
      num d.length * (s.all d - s.all (x :: d)) + (a-1)*s.all (x :: d) := by
    rw [← casesSum s (s.all d) (s.all (x :: d)) d hd]
    apply sumEq
    intro i
    by_cases hi : i ∈ d
    · rw [already s d i hi]; simp [hi]
    · rw [exchange s d i x hi hx]; simp [hi]
  rw [extensions] at split
  grind

/-- Common inclusion probability in an exchangeable sample of fixed size. -/
theorem sampling (s : Sample O H a r) (d : List O) (hd : d.Nodup)
    (hs : num d.length ≤ a-1) : s.all d = factor a r d.length := by
  induction d with
  | nil =>
    unfold Sample.all joint
    rw [List.length_nil, factor, ← s.norm]
    apply sumEq
    intro h
    rw [word]; grind
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hd
    rw [List.length_cons, num] at hs
    have e := one_more s l i hi hl
    have p : 0 < a-1-num l.length := by grind
    rw [List.length_cons, factor, ← ih hl (by grind)]
    have u := clear_right (r-num l.length) (a-1-num l.length) (by grind)
    apply le_antisymm
    · apply (mul_le_mul_iff_of_pos_left p).mp
      rw [e]
      have h := congrArg (fun z => z * s.all l) u
      grind
    · apply (mul_le_mul_iff_of_pos_left p).mp
      rw [e]
      have h := congrArg (fun z => z * s.all l) u
      grind

/-- A positive d-dependent bound. beta k = (1/6)^k. -/
def beta : Nat → R
  | 0 => 1
  | k+1 => beta k / 6

theorem beta_step (k : Nat) : 6 * (beta (k+1) : R) = beta k := by
  rw [beta]
  have := clear_right (beta k : R) 6 (by grind)
  grind

theorem beta_pos (k : Nat) : 0 < (beta k : R) := by
  induction k with
  | zero => rw [beta]; grind
  | succ k ih =>
    have : 6 * (beta (k+1) : R) = beta k := beta_step _
    grind

theorem beta_anti {k b : Nat} (hk : k ≤ b) : (beta b : R) ≤ beta k := by
  induction b with
  | zero =>
    have : k = 0 := by omega
    rw [this]; grind
  | succ b ih =>
    by_cases h' : k ≤ b
    · have he : 6 * (beta (b+1) : R) = beta b := beta_step _
      have hb : 0 < (beta (b+1) : R) := beta_pos _
      have := ih h'
      grind
    · have : k = b+1 := by omega
      rw [this]; grind

theorem factor_lower (ha : 2 ≤ a) (hr : a ≤ 3*r) (k : Nat)
    (hk : 6 * num k ≤ a) : beta k ≤ factor a r k := by
  induction k with
  | zero => simp only [beta, factor]; grind
  | succ k ih =>
    rw [num] at hk
    have hd : 0 < a-1-num k := by grind
    have hp := clear_right (r-num k) (a-1-num k) (by grind)
    have h1 : 1 ≤ 6*((r-num k)/(a-1-num k)) := by
      apply (mul_le_mul_iff_of_pos_right hd).mp
      grind
    have hb : 0 < (beta k : R) := beta_pos _
    have h2 := ih (by grind)
    have h3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ factor a r k by grind)
    have he : 6 * (beta (k+1) : R) = beta k := beta_step _
    rw [factor]; grind

/-- An outcome with absent markers contributes zero. When markers are present,
    the tested non-owner slots must be distinct. A non-vacant outcome needs no
    distinctness assumption. -/
def numerator (sol : List Ω) (w : Ω → R) (bit : Ω → I → R)
    (kern : Ω → Sample O H a r) (slot : Ω → I → O) (g d : List I) : R :=
  addUp sol (fun ω => w ω * word (bit ω) g * (kern ω).all (d.map (slot ω)))

theorem reduce_num (sol : List Ω) (w : Ω → R) (bit : Ω → I → R)
    (kern : Ω → Sample O H a r) (slot : Ω → I → O) (g d : List I)
    (hs : num d.length ≤ a-1)
    (separate : ∀ ω, word (bit ω) g ≠ 0 → (d.map (slot ω)).Nodup) :
    numerator sol w bit kern slot g d = factor a r d.length * joint sol w bit g := by
  unfold numerator joint
  rw [← sumScale]
  apply sumEq
  intro ω
  by_cases h : word (bit ω) g = 0
  · rw [h]; grind
  · rw [sampling _ _ (separate ω h) (by rw [List.length_map]; exact hs), List.length_map]
    grind

def pTest (sol : List Ω) (w : Ω → R) (bit : Ω → I → R)
    (kern : Ω → Sample O H a r) (slot : Ω → I → O) (i : I) (d : List I) : R :=
  numerator sol w bit kern slot (i :: d) d / joint sol w bit [i]

def rTest (sol : List Ω) (w : Ω → R) (bit : Ω → I → R)
    (kern : Ω → Sample O H a r) (slot : Ω → I → O) (d : List I) : R :=
  numerator sol w bit kern slot d d

/-- Use the same solution law for the pending owner, and bias it by vacancy
    for the next marker. In the actual uniform-order model these mixture weights
    follow from the constant chances j/a and 1/a for the designated owner. -/
theorem identities (sol : List Ω) (w : Ω → R) (bit : Ω → I → R)
    (nextK waitK : Ω → Sample O H a r) (slot : Ω → I → O) (i : I) (d : List I)
    (hv : 0 < joint sol w bit [i]) (hs : num d.length ≤ a-1)
    (separate : ∀ ω, word (bit ω) d ≠ 0 → (d.map (slot ω)).Nodup) :
    factor a r d.length * joint sol w bit (i :: d) =
      joint sol w bit [i] * pTest sol w bit nextK slot i d ∧
    factor a r d.length * joint sol w bit d = rTest sol w bit waitK slot d := by
  constructor
  · have hh (ω : Ω) (h : word (bit ω) (i :: d) ≠ 0) : (d.map (slot ω)).Nodup := by
      apply separate ω
      intro hx
      rw [word, hx] at h; grind
    unfold pTest
    have e := clear_right (numerator sol w bit nextK slot (i :: d) d)
      (joint sol w bit [i]) (by grind)
    have e' := reduce_num sol w bit nextK slot (i :: d) d hs hh
    grind
  · exact (reduce_num sol w bit waitK slot d d hs separate).symm

theorem floor_bound {b k : Nat} (ha : 2 ≤ a) (hr : a ≤ 3*r)
    (hb : 6 * num b ≤ a) (hk : k ≤ b) :
    num k ≤ a - 1 ∧ beta b ≤ factor a r k := by
  have hn : (num k : R) ≤ num b := num_le hk
  exact ⟨by grind, le_trans (beta_anti hk) (factor_lower ha hr k (by grind))⟩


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

def total (a r : R) (m : Bool) : R := if m then 1 else a-r

omit [DecidableEq O] in
theorem countStatus (t : Stage O H a r) (m : Bool) (h : H) :
    t.status m h none + addUp t.pop (fun i => t.status m h (some i)) = total a r m := by
  cases m with
  | true => exact t.nextCount h
  | false =>
    simp only [status, Bool.false_eq_true, ite_false, total, sumMinus, fixed, t.size]
    have := t.earlyCount h
    grind

def prob (t : Stage O H a r) (m : Bool) (i : Option O) : R :=
  addUp t.hist (fun h => t.mass h * t.status m h i)

omit [DecidableEq O] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem exchangeProb (t : Stage O H a r) (m : Bool) (i j : Option O) :
    t.prob m i = t.prob m j := by
  obtain ⟨σ, hp, hs⟩ := t.symm i j
  unfold prob
  rw [← reorder (fun h => t.mass h * t.status m h i) hp, mapped]
  apply sumEq
  intro h
  simp only [status, (hs h).1, (hs h).2.1, (hs h).2.2.1]

omit [DecidableEq O] in
theorem ownerProb (t : Stage O H a r) (m : Bool) :
    a * t.prob m none = total a r m := by
  have h1 : addUp t.pop (fun i => t.prob m (some i)) = (a-1) * t.prob m none := by
    rw [← t.size, ← fixed]
    apply sumEq
    intro i
    exact t.exchangeProb m _ _
  have h2 : t.prob m none + addUp t.pop (fun i => t.prob m (some i)) = total a r m := by
    unfold prob
    rw [swap t.pop t.hist (fun i h => t.mass h * t.status m h (some i))]
    simp only [sumScale]
    rw [← sumPlus]
    calc
      _ = addUp t.hist (fun h => t.mass h * total a r m) := by
        apply sumEq
        intro h
        have := congrArg (fun z => t.mass h * z) (t.countStatus m h)
        grind
      _ = _ := by rw [sumScaleR, t.norm]; grind
  grind

omit [DecidableEq O] in
theorem posProb (t : Stage O H a r) (m : Bool) (ha : 0 < a) (hr : r < a) :
    0 < t.prob m none := by
  apply (mul_lt_mul_iff_of_pos_left ha).mp
  rw [t.ownerProb]
  unfold total
  split <;> grind

/-- Restrict to a status event, reweight and discard the owner. -/
def condition (t : Stage O H a r) (m : Bool) (ha : 0 < a) (hr : r < a) : Sample O H a r where
  pop := t.pop
  hist := t.hist
  mass := fun h => (t.mass h * t.status m h none) / t.prob m none
  seen := fun h i => t.earlier h (some i)
  once := t.once
  full := t.full
  size := t.size
  norm := by
    have hp := t.posProb m ha hr
    simp only [Field.div_eq_mul_inv, sumScaleR]
    exact Field.mul_inv_cancel (show t.prob m none ≠ 0 by grind)
  nonneg := by
    intro h
    have hp := t.posProb m ha hr
    have st : 0 ≤ t.status m h none := by
      have := t.nextBit h none
      have := t.earlyBit h none
      unfold status; split <;> grind
    apply (mul_le_mul_iff_of_pos_right hp).mp
    rw [clear_right _ _ (by grind)]
    have := mul_nonneg (t.nonneg h) st
    grind
  bit := fun h i => t.earlyBit h (some i)
  count := by
    intro h hs
    have he := t.earlyBit h none
    have hd := t.apart h none
    have hc := t.earlyCount h
    rw [Field.div_eq_mul_inv] at hs
    unfold status at hs
    split at hs <;> grind
  symm := by
    intro i j
    obtain ⟨σ, hp, hs⟩ := t.symm (some i) (some j)
    refine ⟨σ, hp, ?_⟩
    intro h
    have hw := (hs h).2.2.2 none (by simp) (by simp)
    refine ⟨?_, (hs h).2.1, ?_⟩
    · simp only [status, (hs h).1, hw.1, hw.2]
    · intro k hi hj
      exact ((hs h).2.2.2 (some k) (by simp [hi]) (by simp [hj])).1

end Stage

namespace Stage

def raw (t : Stage O H a r) (m : Bool) (d : List O) : R :=
  addUp t.hist (fun h => t.mass h * t.status m h none *
    word (fun i => t.earlier h (some i)) d)

omit [DecidableEq O] in
theorem conditional (t : Stage O H a r) (m : Bool) (d : List O) (ha : 0 < a) (hr : r < a) :
    t.raw m d = t.prob m none * (t.condition m ha hr).all d := by
  have hp := t.posProb m ha hr
  unfold raw Sample.all joint
  change _ = t.prob m none * addUp t.hist _
  rw [← sumScale]
  apply sumEq
  intro h
  change _ = t.prob m none * (((t.mass h * t.status m h none) / t.prob m none) *
    word (fun i => t.earlier h (some i)) d)
  have e := clear_right (t.mass h * t.status m h none) (t.prob m none) (by grind)
  calc
    _ = (t.mass h * t.status m h none / t.prob m none * t.prob m none) *
        word (fun i => t.earlier h (some i)) d := by rw [e]
    _ = _ := by grind

/-- True gates on the marker being present as well as being next.
    False only tests that the owner is pending. -/
def gate (m : Bool) (i : I) : List I := if m then [i] else []

def condEvent (sol : List Ω) (w : Ω → R) (bit : Ω → I → R)
    (ord : Ω → Stage O H a r) (slot : Ω → I → O) (i : I) (d : List I) (m : Bool) : R :=
  addUp sol (fun ω => w ω * word (bit ω) (gate m i) * word (bit ω) d *
    (ord ω).raw m (d.map (slot ω))) /
  addUp sol (fun ω => w ω * word (bit ω) (gate m i) * (ord ω).prob m none)

theorem div_id {x y z f : R} (hy : 0 < y) (hz : 0 < z) :
    f * x = y * (x * (z*f) / (y*z)) := by
  have hp : 0 < y * z := mul_pos hy hz
  have e := clear_right (x * (z*f)) (y*z) (by grind)
  have h : f * x * z = (y * (x * (z*f) / (y*z))) * z := by grind
  apply le_antisymm <;> apply (mul_le_mul_iff_of_pos_right hz).mp <;> grind

omit [DecidableEq O] in
/-- For either status, the probability of the owner condition is independent
    of the full solution. -/
theorem ownerLaw (t : Stage O H a r) (m : Bool) (ha : 0 < a) :
    t.prob m none = total a r m / a := by
  have h1 := t.ownerProb m
  have h2 := clear_right (total a r m) a (by grind)
  apply le_antisymm <;> apply (mul_le_mul_iff_of_pos_left ha).mp <;> grind

theorem gate_identity (sol : List Ω) (w : Ω → R) (bit : Ω → I → R)
    (ord : Ω → Stage O H a r) (slot : Ω → I → O) (i : I) (d : List I)
    (ha : 0 < a) (hr : r < a) (hs : num d.length ≤ a-1)
    (separate : ∀ ω, word (bit ω) d ≠ 0 → (d.map (slot ω)).Nodup)
    (m : Bool) (hv : 0 < joint sol w bit (gate m i)) :
    factor a r d.length * joint sol w bit (gate m i ++ d) =
      joint sol w bit (gate m i) * condEvent sol w bit ord slot i d m := by
  have hp : 0 < total a r m / a := by
    apply (mul_lt_mul_iff_of_pos_right ha).mp
    rw [clear_right _ _ (by grind)]
    unfold total; split <;> grind
  unfold condEvent
  have h1 : addUp sol (fun ω => w ω * word (bit ω) (gate m i) * (ord ω).prob m none) =
      joint sol w bit (gate m i) * (total a r m / a) := by
    unfold joint
    rw [← sumScaleR]
    apply sumEq
    intro ω
    rw [ownerLaw _ m ha]
  have h2 : addUp sol (fun ω => w ω * word (bit ω) (gate m i) * word (bit ω) d *
      (ord ω).raw m (d.map (slot ω))) =
      joint sol w bit (gate m i ++ d) * (total a r m / a * factor a r d.length) := by
    unfold joint
    rw [← sumScaleR]
    apply sumEq
    intro ω
    have hw : word (bit ω) (gate m i ++ d) = word (bit ω) (gate m i) * word (bit ω) d := by
      cases m <;> simp only [gate, Bool.false_eq_true, ite_false, ite_true, List.cons_append,
        List.nil_append, word] <;> grind
    rw [hw]
    by_cases h : word (bit ω) d = 0
    · rw [h]; grind
    · rw [conditional _ _ _ ha hr, ownerLaw _ m ha,
        sampling _ _ (separate ω h) (by rw [List.length_map]; exact hs), List.length_map]
      grind
  rw [h1,h2]
  exact div_id hv hp

/-- The two mass identities of Lemma 8, now with both tests expressed as raw
    conditional probabilities under the same underlying stage. -/
theorem tests (sol : List Ω) (w : Ω → R) (bit : Ω → I → R)
    (ord : Ω → Stage O H a r) (slot : Ω → I → O) (i : I) (d : List I)
    (hn : addUp sol w = 1) (hv : 0 < joint sol w bit [i]) (ha : 0 < a) (hr : r < a)
    (hs : num d.length ≤ a-1)
    (separate : ∀ ω, word (bit ω) d ≠ 0 → (d.map (slot ω)).Nodup) :
    factor a r d.length * joint sol w bit (i :: d) =
      joint sol w bit [i] * condEvent sol w bit ord slot i d true ∧
    factor a r d.length * joint sol w bit d = condEvent sol w bit ord slot i d false := by
  constructor
  · exact gate_identity sol w bit ord slot i d ha hr hs separate true hv
  · have j : joint sol w bit [] = 1 := by
      unfold joint
      rw [← hn]
      apply sumEq
      intro ω; rw [word]; grind
    have g := gate_identity sol w bit ord slot i d ha hr hs separate false
      (show 0 < joint sol w bit [] by grind)
    change factor a r d.length * joint sol w bit d =
      joint sol w bit [] * condEvent sol w bit ord slot i d false at g
    rw [j] at g
    grind

end Stage

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableEq O] in
/-- The non-owner indexing need only be injective on the other vacant
    markers. Its values on occupied labels can be arbitrary. -/
theorem separate_slots {bit : Ω → I → R} {slot : Ω → I → O} {i : I}
    (inj : ∀ ω x y, x ≠ i → y ≠ i → bit ω x ≠ 0 → bit ω y ≠ 0 →
      slot ω x = slot ω y → x = y) {d : List I} (hd : (i :: d).Nodup)
    (ω : Ω) (h : word (bit ω) d ≠ 0) : (d.map (slot ω)).Nodup := by
  induction d with
  | nil => simp
  | cons x u ih =>
    obtain ⟨ho,hu⟩ := List.nodup_cons.mp hd
    obtain ⟨hx,hh⟩ := List.nodup_cons.mp hu
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro he
      obtain ⟨y,hy,hyx⟩ := List.mem_map.mp he
      have hyi : y ≠ i := fun e => ho (e ▸ List.mem_cons_of_mem _ hy)
      have hxi : x ≠ i := by intro e; apply ho; simp [e]
      have hxy := inj ω y x hyi hxi (oneWord h y (by simp [hy])) (oneWord h x (by simp)) hyx
      exact hx (hxy ▸ hy)
    · apply ih
      · exact List.nodup_cons.mpr ⟨fun hi => ho (List.mem_cons_of_mem _ hi), hh⟩
      · intro he
        rw [word, he] at h; grind

/-- For every admissible tested marker set, both test equations hold with a
    common lower bound that depends only on the list width b. No lower bound
    on the probability of vacancy of i is required. -/
theorem owner_tests {sol : List Ω} {w : Ω → R} {bit : Ω → I → R}
    (ord : Ω → Stage O H a r) (slot : Ω → I → O) (i : I) (d : List I)
    (hn : addUp sol w = 1) (hv : 0 < joint sol w bit [i])
    (ha : 2 ≤ a) (hr : a ≤ 3*r) (hr' : r < a)
    {b : Nat} (hb : 6 * num b ≤ a) (hk : d.length ≤ b) (hd : (i :: d).Nodup)
    (inj : ∀ ω x y, x ≠ i → y ≠ i → bit ω x ≠ 0 → bit ω y ≠ 0 →
      slot ω x = slot ω y → x = y) :
    beta b ≤ factor a r d.length ∧
    factor a r d.length * joint sol w bit (i :: d) =
      joint sol w bit [i] * Stage.condEvent sol w bit ord slot i d true ∧
    factor a r d.length * joint sol w bit d = Stage.condEvent sol w bit ord slot i d false := by
  obtain ⟨hs,hf⟩ := floor_bound ha hr hb hk
  exact ⟨hf, Stage.tests sol w bit ord slot i d hn hv (by grind) hr' hs (separate_slots inj hd)⟩
end G2.Marker
