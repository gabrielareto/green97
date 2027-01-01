module


@[expose] public section

section
-- G2/Base.lean
/- Finite sums and absolute values, adapted from the earlier queens Matrix.lean. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
namespace G2
variable {R I J : Type} [Field R]
def addUp (s : List I) (f : I → R) : R := match s with
  | [] => 0
  | i :: t => f i + addUp t f

theorem sumEq (s : List I) {f g : I → R} (h : ∀ i, f i = g i) :
    addUp s f = addUp s g := by rw [funext h]

theorem sumPlus (s : List I) (f g : I → R) :
    addUp s (fun i => f i + g i) = addUp s f + addUp s g := by
  induction s with
  | nil => simp only [addUp]; grind
  | cons i t ih => simp only [addUp, ih]; grind

theorem sumMinus (s : List I) (f g : I → R) :
    addUp s (fun i => f i - g i) = addUp s f - addUp s g := by
  induction s with
  | nil => simp only [addUp]; grind
  | cons i t ih => simp only [addUp, ih]; grind

theorem sumScale (s : List I) (a : R) (f : I → R) :
    addUp s (fun i => a * f i) = a * addUp s f := by
  induction s with
  | nil => simp only [addUp]; grind
  | cons i t ih => simp only [addUp, ih]; grind

theorem sumScaleR (s : List I) (f : I → R) (a : R) :
    addUp s (fun i => f i * a) = addUp s f * a := by
  induction s with
  | nil => simp only [addUp]; grind
  | cons i t ih => simp only [addUp, ih]; grind

theorem swap (s : List I) (t : List J) (f : I → J → R) :
    addUp s (fun i => addUp t (f i)) = addUp t (fun j => addUp s (fun i => f i j)) := by
  induction s with
  | nil =>
    simp only [addUp]
    induction t with
    | nil => rfl
    | cons j u ih => simp only [addUp]; grind
  | cons i u ih => simp only [addUp, sumPlus, ih]

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem mono (s : List I) {f g : I → R} (h : ∀ i, f i ≤ g i) :
    addUp s f ≤ addUp s g := by
  induction s with
  | nil => simp only [addUp]; grind
  | cons i t ih => have := h i; simp only [addUp]; grind

variable [DecidableLE R]

def mag (x : R) : R := if 0 ≤ x then x else -x

theorem positive (x : R) : 0 ≤ mag x := by unfold mag; split <;> grind

theorem twoSides {x c : R} : mag x ≤ c ↔ -c ≤ x ∧ x ≤ c := by
  unfold mag
  split <;> grind

theorem triangle (x y : R) : mag (x+y) ≤ mag x + mag y := by
  have h := (twoSides (x := x) (c := mag x)).mp (by grind)
  have k := (twoSides (x := y) (c := mag y)).mp (by grind)
  apply twoSides.mpr
  grind

theorem magTimes (x y : R) : mag (x*y) ≤ mag x * mag y := by
  apply twoSides.mpr
  by_cases a : 0 ≤ x <;> by_cases b : 0 ≤ y
  · have := mul_nonneg a b; simp [mag, a, b]; grind
  · have := mul_nonneg a (show 0 ≤ -y by grind); simp [mag, a, b]; grind
  · have := mul_nonneg (show 0 ≤ -x by grind) b; simp [mag, a, b]; grind
  · have := mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -y by grind); simp [mag, a, b]; grind

theorem sumMag (s : List I) (f : I → R) :
    mag (addUp s f) ≤ addUp s (fun i => mag (f i)) := by
  induction s with
  | nil => simp only [addUp]; unfold mag; grind
  | cons i t ih =>
    have ht := triangle (f i) (addUp t f)
    simp only [addUp]
    grind

end G2

end

section
-- G2/Lists.lean
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
namespace G2
variable {R I Ω J : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def word (f : I → R) : List I → R
  | [] => 1
  | i::D => f i * word f D

def joint (s : List Ω) (w : Ω → R) (bit : Ω → I → R) (D : List I) :=
  addUp s (fun ω => w ω * word (bit ω) D)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem sum_zero (s : List I) : addUp s (fun _ => (0:R)) = 0 := by
  induction s with
  | nil => rfl
  | cons i l ih => simp only [addUp, ih]; grind

theorem monoOn (s : List I) {f g : I → R} (h : ∀ i ∈ s, f i ≤ g i) :
    addUp s f ≤ addUp s g := by
  induction s with
  | nil => simp only [addUp]; grind
  | cons i l ih =>
    have := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    have := h i (by simp)
    simp only [addUp]; grind

theorem szero_le (s : List I) {f : I → R} (h : ∀ i, 0 ≤ f i) : 0 ≤ addUp s f := by
  rw [← sum_zero s]
  exact mono s h

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem one_sum (s : List I) (b : R) :
    addUp s (fun _ => b) = b * addUp s (fun _ => (1:R)) := by
  rw [← sumScale]
  apply sumEq
  intro i
  grind

theorem word01 {f : I → R} (h : ∀ i, f i = 0 ∨ f i = 1) (D : List I) :
    word f D = 0 ∨ word f D = 1 := by
  induction D with
  | nil => exact .inr rfl
  | cons i D ih => have := h i; simp only [word]; grind

theorem joint01 {s : List Ω} {w : Ω → R} {bit : Ω → I → R}
    (hw : ∀ ω, 0 ≤ w ω) (hn : addUp s w = 1)
    (hb : ∀ ω i, bit ω i = 0 ∨ bit ω i = 1) (D : List I) :
    0 ≤ joint s w bit D ∧ joint s w bit D ≤ 1 := by
  unfold joint
  constructor
  · apply szero_le; intro ω; have := hw ω; rcases word01 (hb ω) D with h|h <;> rw [h] <;> grind
  · apply le_trans _ (show addUp s w ≤ 1 by grind)
    apply mono
    intro ω
    have := hw ω
    rcases word01 (hb ω) D with h|h <;> rw [h] <;> grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem jointNil {s : List Ω} {w : Ω → R} (hn : addUp s w = 1)
    (bit : Ω → I → R) : joint s w bit [] = 1 := by
  unfold joint
  rw [← hn]
  apply sumEq
  intro ω
  simp only [word]; grind

theorem jointHead {s : List Ω} {w : Ω → R} {bit : Ω → I → R}
    (hw : ∀ ω, 0 ≤ w ω) (hb : ∀ ω i, bit ω i = 0 ∨ bit ω i = 1)
    (i : I) (D : List I) : joint s w bit (i::D) ≤ joint s w bit [i] := by
  apply mono
  intro ω
  have := hw ω
  simp only [word]
  rcases hb ω i with u|u <;> rcases word01 (hb ω) D with h|h <;> rw [u,h] <;> grind
end G2

end

section
-- G2/Pinsker.lean
/- Finite event bounds for Lemma 8, valid with one-sided support.

   Arithmetic midpoint tangent bounds suffice for a Pinsker-type inequality
   with a looser constant. This avoids square roots and integration.
   The two hypotheses on log are required only on the positive half-line. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
namespace G2
variable {R I : Type} [Field R]

def info (log : R → R) (x y : R) := x * log (x/y) - x + y

def kl (log : R → R) (s : List I) (p q : I → R) :=
  addUp s (fun i => p i * log (p i / q i))

def event (s : List I) (p : I → R) (E : I → Bool) :=
  addUp s (fun i => if E i then p i else 0)

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

structure LogLaw (log : R → R) : Prop where
  quot (x y : R) (hx : 0 < x) (hy : 0 < y) : log (x/y) = log x - log y
  tangent (x : R) (hx : 0 < x) : log x ≤ x - 1

variable {log : R → R}

theorem pinCancel {x y : R} (hy : 0 < y) : (x/y)*y = x := by
  have h := Field.mul_inv_cancel (show y ≠ 0 by grind)
  rw [Field.div_eq_mul_inv]
  calc
    _ = x*(y*y⁻¹) := by grind
    _ = x := by rw [h]; grind

theorem pinSquare (x : R) : 0 ≤ x*x := by
  have := sq_nonneg (a:=x)
  grind

theorem pinLower (law : LogLaw log) {x y : R} (hx : 0 < x) (hy : 0 < y) :
    x-y ≤ x*(log x - log y) := by
  have eq : y/x*x = y := pinCancel hx
  have hp : 0 < y/x := by
    by_cases h : 0 < y/x
    · exact h
    · have := mul_nonneg (show 0 ≤ -(y/x) by grind) (show 0 ≤ x by grind)
      grind
  have h := law.tangent (y/x) hp
  rw [law.quot y x hy hx] at h
  have := mul_le_mul_of_nonneg_right h (show 0 ≤ x by grind)
  grind

-- x = 0 allows y = 0. No particular value of log 0 is required.
theorem infoNonneg (law : LogLaw log) {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : 0 < x → 0 < y) : 0 ≤ info log x y := by
  unfold info
  by_cases hp : 0 < x
  · rw [law.quot x y hp (hs hp)]
    have := pinLower law hp (hs hp)
    grind
  · have h0 : x = 0 := by grind
    rw [h0]
    grind

-- Add the lower tangents at x/m and m/y, where m=(x+y)/2.
theorem infoTriangular (law : LogLaw log) {x y : R} (hx : 0 ≤ x) (_hy : 0 ≤ y)
    (hs : 0 < x → 0 < y) : (x-y)*(x-y) ≤ 2*(x+y)*info log x y := by
  unfold info
  by_cases hp : 0 < x
  · have hq := hs hp
    rw [law.quot x y hp hq]
    let m := (x+y)/2
    have hm : m*2 = x+y := pinCancel (show (0:R) < 2 by grind)
    have hmp : 0 < m := by grind
    have h1 := mul_le_mul_of_nonneg_left (pinLower law hp hmp) (show 0 ≤ m by grind)
    have h2 := mul_le_mul_of_nonneg_left (pinLower law hmp hq) hx
    calc
      _ = 4*((x-m)*m + (m-y)*x - m*x + m*y) + (x+y-m*2)*(x+y-m*2) := by grind
      _ = 4*((x-m)*m + (m-y)*x - m*x + m*y) := by rw [hm]; grind
      _ ≤ 4*((x*(log x - log m))*m + (m*(log m - log y))*x - m*x + m*y) := by grind
      _ = 2*(m*2)*(x*(log x - log y) - x + y) := by grind
      _ = _ := by rw [hm]
  · have h0 : x = 0 := by grind
    rw [h0]
    have := pinSquare y
    grind

theorem infoBound (law : LogLaw log) {x y : R} (hx : 0 ≤ x) (hX : x ≤ 1)
    (hy : 0 < y) (hY : y ≤ 1) : (x-y)*(x-y) ≤ 4*info log x y := by
  have hy0 : 0 ≤ y := by grind
  have h := infoTriangular law hx hy0 (fun _ => hy)
  have he := infoNonneg law hx hy0 (fun _ => hy)
  have hm := mul_le_mul_of_nonneg_right (show 2*(x+y) ≤ 4 by grind) he
  grind

theorem pinDual (law : LogLaw log) {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : 0 < x → 0 < y) (t : R) :
    2*t*(x-y) ≤ t*t*(x+y) + 2*info log x y := by
  by_cases hp : 0 < x+y
  · have h := infoTriangular law hx hy hs
    have hsquare := pinSquare (t*(x+y)-(x-y))
    apply (mul_le_mul_iff_of_pos_left hp).mp
    grind
  · have h := infoNonneg law hx hy hs
    have ex : x = 0 := by grind
    have ey : y = 0 := by grind
    rw [ex,ey] at h ⊢
    grind

-- The two signs center the event. For probability mass functions the
-- centered difference sums to twice the original event difference.
theorem pinSign (law : LogLaw log) {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : 0 < x → 0 < y) (t : R) (b : Bool) :
    2*t*(2*((if b then x else 0) - (if b then y else 0)) - (x-y))
      ≤ t*t*(x+y) + 2*info log x y := by
  cases b
  · have := pinDual law hx hy hs (-t)
    simp
    grind
  · have := pinDual law hx hy hs t
    simp
    grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem infoSum (log : R → R) (s : List I) (p q : I → R) (hP : addUp s p = 1)
    (hQ : addUp s q = 1) : addUp s (fun i => info log (p i) (q i)) = kl log s p q := by
  unfold info kl
  rw [sumPlus, sumMinus, hP, hQ]
  grind

-- A Pinsker-type inequality. The constant here is 1, compared with the
-- optimal 1/2 for natural logarithms. A repeated list index is a repeated atom.
theorem eventKL (law : LogLaw log) (s : List I) (p q : I → R) (E : I → Bool)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hs : ∀ i, 0 < p i → 0 < q i)
    (hP : addUp s p = 1) (hQ : addUp s q = 1) :
    (event s p E - event s q E)*(event s p E - event s q E) ≤ kl log s p q := by
  let t := event s p E - event s q E
  have h := mono s (fun i => pinSign law (hp i) (hq i) (hs i) t (E i))
  rw [sumScale, sumMinus, sumScale, sumMinus, sumMinus,
      sumPlus, sumScale, sumPlus, sumScale, infoSum log s p q hP hQ, hP, hQ] at h
  change 2*t*(2*(event s p E - event s q E)-(1-1)) ≤
      t*t*(1+1) + 2*kl log s p q at h
  unfold t at h
  grind

theorem klNonneg (law : LogLaw log) (s : List I) (p q : I → R)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hs : ∀ i, 0 < p i → 0 < q i)
    (hP : addUp s p = 1) (hQ : addUp s q = 1) : 0 ≤ kl log s p q := by
  let E := fun _ : I => true
  exact le_trans (pinSquare _) (eventKL law s p q E hp hq hs hP hQ)

end G2

end

section
-- G2/Occurrence.lean
/- A deterministic bound on a sum of square-free monomials. Each label
   can be charged only as many times as it occurs in the input list. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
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

omit [DecidableLE R] in
theorem sq0 (x : R) : 0 ≤ x*x := by have := sq_nonneg (a:=x); grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R] [DecidableEq I] in
theorem onEq (s : List I) {f g : I → R} (h : ∀ i ∈ s, f i = g i) :
    addUp s f = addUp s g := by
  induction s with
  | nil => rfl
  | cons i l ih =>
    rw [addUp, addUp, h _ (by simp), ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

omit [DecidableLE R] in
theorem single (idx : List I) (nd : idx.Nodup) (f : I → R) (j : I) :
    addUp idx (fun i => (hit i j : R) * f i) = if j ∈ idx then f j else 0 := by
  induction idx with
  | nil => simp [addUp]
  | cons i idx ih =>
    obtain ⟨h,hh⟩ := List.nodup_cons.mp nd
    rw [addUp, ih hh]
    simp only [hit, List.mem_cons]
    grind

omit [DecidableLE R] in
theorem doubleCount (L : List (R × List I)) (idx : List I)
    (nd : idx.Nodup) (covers : ∀ e ∈ L, ∀ i ∈ e.2, i ∈ idx) (f : I → R) :
    addUp L (fun e => addUp e.2 f) = addUp idx (fun i => occ L i * f i) := by
  unfold occ
  simp only [← sumScaleR]
  rw [swap idx L (fun i e => addUp e.2 (fun j => (hit i j : R) * f i))]
  apply onEq
  intro e he
  rw [swap idx e.2 (fun i j => (hit i j : R) * f i)]
  apply onEq
  intro j hj
  rw [single idx nd f j]
  simp [covers e he j hj]

def LocalSq (V : List I → R) (ref b : I → R) (idx : List I) (k : Nat) : Prop :=
  ∀ i ∈ idx, ∀ D : List I, (i::D).Nodup → D.length < k →
   (∀ j ∈ D, j ∈ idx) →
   (V (i::D) - ref i * V D)*(V (i::D) - ref i * V D) ≤ b i

omit [DecidableEq I] in
theorem charge {V : List I → R} {ref b : I → R} {idx : List I} {k : Nat}
    (unitV : V [] = 1) (href : ∀ i, 0 ≤ ref i ∧ ref i ≤ 1)
    (step : LocalSq V ref b idx k) (t z : R) (ht : 0 ≤ t) (hz : 0 ≤ z)
    (D : List I) (hd : D.Nodup) (hk : D.length ≤ k) (hin : ∀ i ∈ D, i ∈ idx) :
    2*t*z*mag (V D - word ref D) ≤ addUp D (fun i => t*t + z*z*b i) := by
  induction D with
  | nil =>
    simp only [addUp, word, unitV, mag]
    rw [show (1:R)-1=0 by grind]
    split <;> grind
  | cons i D ih =>
    have hsub : ∀ j ∈ D, j ∈ idx := fun j hj => hin j (List.mem_cons_of_mem _ hj)
    have hlen : D.length < k := by simp only [List.length_cons] at hk; omega
    have hu := ih (List.nodup_cons.mp hd).2 (by omega) hsub
    have hi := step i (hin i (by simp)) D hd hlen hsub
    let x := V (i::D) - ref i * V D
    let y := V D - word ref D
    have hx : mag x*mag x ≤ b i := by
      change x*x ≤ b i at hi
      unfold mag; split <;> grind
    have hy := mul_le_mul_of_nonneg_left hx (sq0 z)
    have hs := sq0 (t-z*mag x)
    have hv : 2*t*z*mag x ≤ t*t + z*z*b i := by grind
    have hab : mag (V (i::D) - word ref (i::D)) ≤ mag x + mag y := by
      have h := href i
      have h1 : mag (ref i) ≤ 1 := by unfold mag; grind
      have h2 := mul_le_mul_of_nonneg_right h1 (positive y)
      have h3 := magTimes (ref i) y
      have h4 := triangle x (ref i*y)
      have he : V (i::D) - word ref (i::D) = x + ref i*y := by
        rw [word]; unfold x y; grind
      rw [he]; grind
    have hn := mul_le_mul_of_nonneg_left hab (mul_nonneg (mul_nonneg (show (0:R) ≤ 2 by grind) ht) hz)
    change 2*t*z*mag y ≤ _ at hu
    rw [addUp]
    grind

theorem weightedYoung {L : List (R × List I)} {idx : List I} {k : Nat}
    {V : List I → R} {ref b : I → R} {K H : R} (sp : Sparse L idx k K H)
    (unitV : V [] = 1) (href : ∀ i, 0 ≤ ref i ∧ ref i ≤ 1)
    (step : LocalSq V ref b idx k) (hb : ∀ i ∈ idx, 0 ≤ b i)
    (hK : 0 ≤ K) (t z : R) (ht : 0 ≤ t) (hz : 0 ≤ z) :
    2*t*z*mag (raw L V - raw L (word ref)) ≤
      K*H*(t*t*sizeR idx + z*z*addUp idx b) := by
  let f := fun i => t*t + z*z*b i
  have hn := mul_nonneg (mul_nonneg (show (0:R) ≤ 2 by grind) ht) hz
  have h0 := sumMag L (fun e => e.1 * V e.2 - e.1 * word ref e.2)
  rw [sumMinus] at h0
  apply le_trans (mul_le_mul_of_nonneg_left h0 hn)
  rw [← sumScale]
  have h1 : addUp L (fun e => 2*t*z*mag (e.1 * V e.2 - e.1 * word ref e.2))
      ≤ K * addUp L (fun e => addUp e.2 f) := by
    rw [← sumScale]
    apply monoOn
    intro e he
    let x := V e.2 - word ref e.2
    have a := magTimes e.1 x
    have b1 := mul_le_mul_of_nonneg_right (sp.coeff e he) (positive x)
    have b2 := mul_le_mul_of_nonneg_left (le_trans a b1) hn
    have c := charge unitV href step t z ht hz e.2 (sp.simple e he) (sp.width e he) (sp.inside e he)
    have d := mul_le_mul_of_nonneg_left c hK
    have eq : e.1 * V e.2 - e.1 * word ref e.2 = e.1*x := by unfold x; grind
    rw [eq]
    change K * (2*t*z*mag x) ≤ K * addUp e.2 f at d
    grind
  apply le_trans h1
  rw [doubleCount L idx sp.once sp.inside f]
  have h2 : addUp idx (fun i => occ L i * f i) ≤ H * addUp idx f := by
    rw [← sumScale]
    apply monoOn
    intro i hi
    have := mul_nonneg (sq0 z) (hb i hi)
    have := sq0 t
    exact mul_le_mul_of_nonneg_right (sp.times i hi) (by unfold f; grind)
  have he : addUp idx f = t*t*sizeR idx + z*z*addUp idx b := by
    unfold f sizeR
    rw [sumPlus, one_sum idx (t*t), sumScale idx (z*z) b]
  rw [he] at h2
  have := mul_le_mul_of_nonneg_left h2 hK
  grind

end G2

end

section
-- G2/Cost.lean
/- Convert one middle history stage to a local squared error for each
   marker. The two event probabilities refer to the SAME set of histories.
   No conditional law is requested at a zero vacancy marginal. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
namespace G2
variable {R I Ω J : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def Tests (V : List I → R) (i : I) (k : Nat) (B : R)
    (s : List J) (p q : J → R) : Prop :=
  ∀ D : List I, (i::D).Nodup → D.length < k →
   ∃ (E : J → Bool) (c : R), 0 < c ∧ 1 ≤ B*c ∧
     c * V (i::D) = V [i] * event s p E ∧ c * V D = event s q E

def Probe (log : R → R) (V : List I → R) (i : I) (k : Nat) (B g : R) : Prop :=
  0 ≤ g ∧ (0 < V [i] →
    ∃ (J : Type) (s : List J) (p q : J → R),
       (∀ j, 0 ≤ p j) ∧ (∀ j, 0 ≤ q j) ∧ (∀ j, 0 < p j → 0 < q j) ∧
       addUp s p = 1 ∧ addUp s q = 1 ∧ V [i] * kl log s p q ≤ g ∧
       Tests V i k B s p q)

def Funded (log : R → R) (V : List I → R) (ref : I → R)
    (idx : List I) (k : Nat) (B total : R) : Prop :=
  ∃ g : I → R, (∀ i ∈ idx, Probe log V i k B (g i)) ∧
    addUp idx (fun i => info log (V [i]) (ref i) + g i) ≤ total

theorem sqmono {x y : R} (hx : 0 ≤ x) (h : x ≤ y) : x*x ≤ y*y := by
  have := mul_le_mul_of_nonneg_right h hx
  have := mul_le_mul_of_nonneg_left h (show 0 ≤ y by grind)
  grind

/-- Decondition one event, without paying a reciprocal marginal. -/
theorem oneProbe {x v c B d g l : R}
    (hv : 0 ≤ v) (hv1 : v ≤ 1) (hc : 1 ≤ B*c) (eq : c*x = v*d)
    (hk : d*d ≤ l) (hg : v*l ≤ g) :
    x*x ≤ B*B*g := by
  have hb := sqmono (show 0 ≤ (1:R) by grind) hc
  have h1 := mul_le_mul_of_nonneg_right hb (sq0 x)
  have he : x*x ≤ B*B*(v*(v*(d*d))) := by
    calc
      _ ≤ B*B*((c*x)*(c*x)) := by grind
      _ = _ := by rw [eq]; grind
  have h2 := mul_le_mul_of_nonneg_right hv1 (sq0 d)
  have h3 := mul_le_mul_of_nonneg_left (show v*(d*d) ≤ l by grind) hv
  have h4 := mul_le_mul_of_nonneg_left (le_trans h3 hg) (sq0 B)
  exact le_trans he h4

theorem probeBound {log : R → R} (law : LogLaw log)
    {V : List I → R} {i : I} {k : Nat} {B g : R}
    (pr : Probe log V i k B g) (h01 : ∀ D, 0 ≤ V D ∧ V D ≤ 1)
    (head : ∀ D, V (i::D) ≤ V [i]) (D : List I)
    (nd : (i::D).Nodup) (hk : D.length < k) :
    (V (i::D) - V [i]*V D)*(V (i::D) - V [i]*V D) ≤ B*B*g := by
  by_cases hv : 0 < V [i]
  · obtain ⟨J,s,p,q,hp,hq,hs,hP,hQ,hg,tests⟩ := pr.2 hv
    obtain ⟨E,c,_,hbc,ep,eq⟩ := tests D nd hk
    have hex : c*(V (i::D) - V [i]*V D) =
        V [i]*(event s p E - event s q E) := by
      rw [← eq]; grind
    exact oneProbe (h01 [i]).1 (h01 [i]).2 hbc hex
      (eventKL law s p q E hp hq hs hP hQ) hg
  · have := h01 [i]
    have := h01 (i::D)
    have := head D
    have := mul_nonneg (sq0 B) pr.1
    have he : V [i] = 0 := by grind
    have he' : V (i::D) = 0 := by grind
    rw [he, he']; grind

theorem combineScalar {x v y u g m B : R} (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (hb : 1 ≤ B) (hg : 0 ≤ g) (hm : 0 ≤ m)
    (h1 : (x-v*y)*(x-v*y) ≤ B*B*g) (h2 : (v-u)*(v-u) ≤ 4*m) :
    (x-u*y)*(x-u*y) ≤ 8*B*B*(m+g) := by
  have hy2 := sqmono hy hy1
  have a := mul_le_mul_of_nonneg_right hy2 (sq0 (v-u))
  have b := sq0 ((x-v*y)-(v-u)*y)
  have c := mul_le_mul_of_nonneg_right (sqmono (show 0 ≤ (1:R) by grind) hb) hm
  have d := mul_nonneg (sq0 B) hg
  grind

theorem localCost {log : R → R} (law : LogLaw log)
    {V : List I → R} {idx : List I} {k : Nat} {B total : R} {ref : I → R}
    (fund : Funded log V ref idx k B total)
    (h01 : ∀ D, 0 ≤ V D ∧ V D ≤ 1) (head : ∀ i D, V (i::D) ≤ V [i])
    (href : ∀ i, 0 < ref i ∧ ref i ≤ 1) (hb : 1 ≤ B) :
    ∃ b : I → R, LocalSq V ref b idx k ∧ (∀ i ∈ idx, 0 ≤ b i) ∧
      addUp idx b ≤ 8*B*B*total := by
  obtain ⟨g,pg,pay⟩ := fund
  have hm (i : I) : 0 ≤ info log (V [i]) (ref i) :=
    infoNonneg law (h01 [i]).1 (le_of_lt (href i).1) (fun _ => (href i).1)
  refine ⟨fun i => 8*B*B*(info log (V [i]) (ref i)+g i), ?_, ?_, ?_⟩
  · intro i hi D nd hk _
    exact combineScalar (h01 D).1 (h01 D).2 hb (pg i hi).1 (hm i)
      (probeBound law (pg i hi) h01 (head i) D nd hk)
      (infoBound law (h01 [i]).1 (h01 [i]).2 (href i).1 (href i).2)
  · intro i hi
    have := (pg i hi).1
    have := hm i
    exact mul_nonneg (by have := sq0 B; grind) (by grind)
  · rw [sumScale]
    exact mul_le_mul_of_nonneg_left pay (by have := sq0 B; grind)
end G2

end

section
-- G2/Middle.lean
/- A middle stage can be selected separately for every conditioning event.
   The number of augmented objects a can be quadratic in n. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
namespace G2
variable {R I Ω J : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Lemma 7 applied on a middle third of the stages. Delta may be
    summed over only these stages since all entropy costs are nonnegative.
    Funded records the interpretation of those costs in terms of actual
    event tests. The Stage file supplies the common-factor calculation. -/
def Middle (log : R → R) (V : List I → R) (ref : I → R)
    (idx : List I) (k : Nat) (B budget : R) : Prop :=
  ∃ (a ds : R) (stages : List Nat) (delta : Nat → R),
    0 < a ∧ 0 ≤ ds ∧ a ≤ 6 * sizeR stages ∧
    ds + addUp stages delta ≤ budget ∧
    (∀ j ∈ stages, 0 ≤ delta j) ∧
    (∀ j ∈ stages, Funded log V ref idx k B (ds + a * delta j))

theorem minStage (s : List Nat) (d : Nat → R) (ne : s ≠ []) :
    ∃ j ∈ s, ∀ i ∈ s, d j ≤ d i := by
  induction s with
  | nil => contradiction
  | cons i l ih =>
    by_cases h : l = []
    · exact ⟨i, by simp, by simp [h]⟩
    obtain ⟨j,hj,hmin⟩ := ih h
    by_cases hh : d i ≤ d j
    · refine ⟨i, by simp, ?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with e | e
      · rw [e]; grind
      · exact le_trans hh (hmin t e)
    · refine ⟨j, by simp [hj], ?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with e | e
      · rw [e]; grind
      · exact hmin t e

theorem selectStage {log : R → R} {V : List I → R} {ref : I → R}
    {idx : List I} {k : Nat} {B budget : R} (st : Middle log V ref idx k B budget) :
    Funded log V ref idx k B (6*budget) := by
  obtain ⟨a,ds,s,d,ha,hs,hsize,hpay,hpos,hst⟩ := st
  have ne : s ≠ [] := by
    intro he
    rw [he] at hsize
    simp only [sizeR, addUp] at hsize; grind
  obtain ⟨j,hj,hmin⟩ := minStage s d ne
  obtain ⟨g,pg,target⟩ := hst j hj
  have low := monoOn s (f:=fun _ => d j) hmin
  rw [one_sum] at low
  have h := mul_le_mul_of_nonneg_right hsize (hpos j hj)
  unfold sizeR at h
  refine ⟨g,pg,le_trans target ?_⟩
  grind

/-- Raw observation, normalized only by n, on the given outcome. -/
def observe (n : R) (L : List (R × List I)) (b : I → R) :=
  raw L (word b) / n

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem meanRaw (L : List (R × List I)) (s : List Ω) (w : Ω → R)
    (bit : Ω → I → R) :
    addUp s (fun ω => w ω * raw L (word (bit ω))) = raw L (joint s w bit) := by
  unfold raw joint
  simp only [← sumScale]
  rw [swap s L (fun ω e => w ω * (e.1 * word (bit ω) e.2))]
  apply sumEq
  intro e
  apply sumEq
  intro ω
  grind

theorem clearDen (x : R) {y : R} (hy : 0 < y) : (x/y)*y = x := by
  have h := Field.mul_inv_cancel (show y ≠ 0 by grind)
  rw [Field.div_eq_mul_inv]
  calc
    _ = x*(y*y⁻¹) := by grind
    _ = x := by rw [h]; grind

def norm (w : Ω → R) (p : R) (ω : Ω) := w ω / p

theorem norm_one {s : List Ω} {w : Ω → R} {p : R} (hp : 0 < p) (e : addUp s w = p) :
    addUp s (norm w p) = 1 := by
  unfold norm
  simp only [Field.div_eq_mul_inv, sumScaleR, e]
  exact Field.mul_inv_cancel (by grind)

theorem norm_nn {w : Ω → R} {p : R} (hw : ∀ ω, 0 ≤ w ω) (hp : 0 < p) :
    ∀ ω, 0 ≤ norm w p ω := by
  intro ω
  apply (mul_le_mul_iff_of_pos_right hp).mp
  have := hw ω
  unfold norm
  rw [clearDen _ hp]
  grind

variable [DecidableLE R]
theorem cond_large {L : List (R × List I)} {n t : R} {ref : I → R}
    {s : List Ω} {w : Ω → R} {bit : Ω → I → R}
    (hn : 0 < n) (hw : ∀ ω, 0 ≤ w ω) (hone : addUp s w = 1)
    (dev : (∀ ω ∈ s, t ≤ observe n L (bit ω) - observe n L ref) ∨
           (∀ ω ∈ s, t ≤ observe n L ref - observe n L (bit ω))) :
    n*t ≤ mag (raw L (joint s w bit) - raw L (word ref)) := by
  let m := raw L (word ref)
  let f := fun ω => raw L (word (bit ω))
  rw [← meanRaw]
  have centers : observe n L ref * n = m := clearDen _ hn
  have obs (ω : Ω) : observe n L (bit ω) * n = f ω := clearDen _ hn
  have low (c : R) (h : ∀ ω ∈ s, c ≤ f ω) : c ≤ addUp s (fun ω => w ω * f ω) := by
    have hh := monoOn s (f:=fun ω => w ω * c) (g:=fun ω => w ω * f ω)
      (fun ω hω => mul_le_mul_of_nonneg_left (h ω hω) (hw ω))
    rw [sumScaleR, hone] at hh
    grind
  have high (c : R) (h : ∀ ω ∈ s, f ω ≤ c) : addUp s (fun ω => w ω * f ω) ≤ c := by
    have hh := monoOn s (f:=fun ω => w ω * f ω) (g:=fun ω => w ω * c)
      (fun ω hω => mul_le_mul_of_nonneg_left (h ω hω) (hw ω))
    rw [sumScaleR, hone] at hh
    grind
  change n*t ≤ mag (addUp s (fun ω => w ω * f ω) - m)
  rcases dev with h | h
  · have hh := low (m+n*t) (by
      intro ω hω
      have := mul_le_mul_of_nonneg_right (h ω hω) (show 0 ≤ n by grind)
      have := obs ω
      grind)
    unfold mag; grind
  · have hh := high (m-n*t) (by
      intro ω hω
      have := mul_le_mul_of_nonneg_right (h ω hω) (show 0 ≤ n by grind)
      have := obs ω
      grind)
    unfold mag; grind
end G2

end

section
-- G2/Tail.lean
/- Finite concentration for vacancy lists. The scale h will be n^(-γ)
   and the logarithmic price of a subfamily of mass p is -log p. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
namespace G2
variable {R I Ω J : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [DecidableLE R]

variable [DecidableEq I]

def constant8 (K H A B D : R) := K*H * (K*H*A) * (8*B*B*6*D)

omit [DecidableLE R] in
theorem constPos {K H A B D : R} (hK : 0 < K) (hH : 0 < H)
    (hA : 0 < A) (hB : 1 ≤ B) (hD : 0 < D) : 0 < constant8 K H A B D := by
  have b : 0 < B := by grind
  have kh := mul_pos hK hH
  exact mul_pos (mul_pos kh (mul_pos kh hA))
    (mul_pos (mul_pos (mul_pos (mul_pos (by grind) b) b) (by grind)) hD)

omit [DecidableLE R] in
theorem scaledYoung {x y u K H A B D n t v : R}
    (hK : 0 < K) (hH : 0 < H) (hA : 0 < A) (ht : 0 ≤ t)
    (hx : n*t ≤ x) (hu : u ≤ A*n) (hy : y ≤ 8*B*B*(6*(D*v)))
    (e : 2*t*(K*H*A)*x ≤ K*H*(t*t*u+(K*H*A)*(K*H*A)*y)) :
    n*t*t ≤ constant8 K H A B D * v := by
  let z := K*H*A
  have zpos : 0 < z := mul_pos (mul_pos hK hH) hA
  have z0 : 0 ≤ z := le_of_lt zpos
  have h1 := mul_le_mul_of_nonneg_left hx
    (mul_nonneg (mul_nonneg (show (0:R) ≤ 2 by grind) ht) z0)
  have h2 := mul_le_mul_of_nonneg_left hu (sq0 t)
  have h3 := mul_le_mul_of_nonneg_left hy (sq0 z)
  have h4 : t*t*u+z*z*y ≤ t*t*(A*n)+z*z*(8*B*B*(6*(D*v))) := by grind
  have h5 := mul_le_mul_of_nonneg_left h4 (le_of_lt (mul_pos hK hH))
  apply (mul_le_mul_iff_of_pos_left zpos).mp
  change 2*t*z*x ≤ K*H*(t*t*u+z*z*y) at e
  have key := le_trans (le_trans h1 e) h5
  change z * (n*t*t) ≤ z * (K*H * z * (8*B*B*6*D) * v)
  calc
    _ = 2*t*z*(n*t) - K*H*(t*t*(A*n)) := by unfold z; grind
    _ ≤ _ := by grind

/-- Lemma 8 before the one-sided large-deviation events are selected. -/
theorem conditional8 {L : List (R × List I)} {idx : List I} {k : Nat}
    {log : R → R} (law : LogLaw log) {ref : I → R}
    {s : List Ω} {w : Ω → R} {bit : Ω → I → R}
    {n t K H A B D v : R}
    (sp : Sparse L idx k K H) (hs : sizeR idx ≤ A*n)
    (hK : 0 < K) (hH : 0 < H) (hA : 0 < A) (hB : 1 ≤ B)
    (hn : 0 < n) (ht : 0 ≤ t) (hw : ∀ ω, 0 ≤ w ω) (hone : addUp s w = 1)
    (hbit : ∀ ω i, bit ω i = 0 ∨ bit ω i = 1)
    (href : ∀ i, 0 < ref i ∧ ref i ≤ 1)
    (st : Middle log (joint s w bit) ref idx k B (D*v))
    (dev : (∀ ω ∈ s, t ≤ observe n L (bit ω) - observe n L ref) ∨
           (∀ ω ∈ s, t ≤ observe n L ref - observe n L (bit ω))) :
    n*t*t ≤ constant8 K H A B D * v := by
  obtain ⟨b,step,hb,hpay⟩ := localCost law (selectStage st)
    (joint01 hw hone hbit) (jointHead hw hbit) href hB
  have wy := weightedYoung sp (jointNil hone bit)
    (fun i => ⟨le_of_lt (href i).1, (href i).2⟩) step hb (le_of_lt hK)
    t (K*H*A) ht (le_of_lt (mul_pos (mul_pos hK hH) hA))
  exact scaledYoung hK hH hA ht (cond_large hn hw hone dev) hs hpay wy

/-- The two elementary exponential facts used to convert log cost to a tail. -/
structure ExpLink (log exp : R → R) : Prop where
  nn : ∀ x, 0 ≤ exp x
  upper : ∀ p x, 0 < p → log p ≤ x → p ≤ exp x

/-- Uniform input, with a possibly different stage for each conditioning.
    In particular there is no positive lower bound on the mass of a subfamily. -/
def EveryFamily (log : R → R) (s : List Ω) (w : Ω → R) (bit : Ω → I → R)
    (ref : I → R) (idx : List I) (k : Nat) (B D n h : R) : Prop :=
  ∀ E : Ω → Bool, let u := s.filter E
    let p := addUp u w
    0 < p → Middle log (joint u (norm w p) bit) ref idx k B (D*(n*h-log p))

omit [DecidableLE R] in
theorem convertTail {log exp : R → R} (link : ExpLink log exp)
    {C n t h p : R} (hp : 0 < p) (hC : 0 < C) (hn : 0 < n)
    (cut : 2*C*h ≤ t*t) (cost : n*t*t ≤ C*(n*h-log p)) :
    p ≤ exp (-(n*t*t)/(2*C)) := by
  apply link.upper _ _ hp
  have hc : 0 < 2*C := by grind
  apply (mul_le_mul_iff_of_pos_right hc).mp
  rw [clearDen _ hc]
  have := mul_le_mul_of_nonneg_left cut (le_of_lt hn)
  grind

/-- Each of the two one-sided events is a genuine conditional law. -/
theorem oneTail {L : List (R × List I)} {idx : List I} {k : Nat}
    {log exp : R → R} (law : LogLaw log) (link : ExpLink log exp) {ref : I → R}
    {s : List Ω} {w : Ω → R} {bit : Ω → I → R}
    {n t K H A B D h : R}
    (sp : Sparse L idx k K H) (hs : sizeR idx ≤ A*n)
    (hK : 0 < K) (hH : 0 < H) (hA : 0 < A) (hB : 1 ≤ B) (hD : 0 < D)
    (hn : 0 < n) (ht : 0 ≤ t) (hw : ∀ ω, 0 ≤ w ω)
    (hbit : ∀ ω i, bit ω i = 0 ∨ bit ω i = 1)
    (href : ∀ i, 0 < ref i ∧ ref i ≤ 1)
    (all : EveryFamily log s w bit ref idx k B D n h)
    (cut : 2*constant8 K H A B D*h ≤ t*t)
    (E : Ω → Bool)
    (dev : (∀ ω ∈ s.filter E, t ≤ observe n L (bit ω) - observe n L ref) ∨
           (∀ ω ∈ s.filter E, t ≤ observe n L ref - observe n L (bit ω))) :
    addUp (s.filter E) w ≤ exp (-(n*t*t)/(2*constant8 K H A B D)) := by
  by_cases hp : 0 < addUp (s.filter E) w
  · have hh := conditional8 law sp hs hK hH hA hB hn ht (norm_nn hw hp)
      (norm_one hp rfl) hbit href (all E hp) dev
    exact convertTail link hp (constPos hK hH hA hB hD) hn cut hh
  · exact le_trans (show addUp (s.filter E) w ≤ 0 by grind) (link.nn _)

omit [DecidableLE R] in
theorem unionMass (s : List Ω) (w : Ω → R) (hw : ∀ ω, 0 ≤ w ω)
    (T U V : Ω → Bool) (cov : ∀ ω, T ω = true → U ω = true ∨ V ω = true) :
    addUp (s.filter T) w ≤ addUp (s.filter U) w + addUp (s.filter V) w := by
  induction s with
  | nil => simp only [List.filter_nil, addUp]; grind
  | cons ω s ih =>
    have := cov ω
    have := hw ω
    simp only [List.filter_cons]
    split <;> split <;> split <;> (try simp only [addUp]) <;> grind

def tailMass (s : List Ω) (w : Ω → R) (d : Ω → R) (t : R) :=
  addUp (s.filter (fun ω => decide (t ≤ mag (d ω)))) w

/-- Finite form of G2.1, Lemma 8. This theorem works with any positive constants
    satisfying the bounds. For G2, h = n^(-γ), k = 2d and B = 6^k suffice. -/
theorem lemma8 {L : List (R × List I)} {idx : List I} {k : Nat}
    {log exp : R → R} (law : LogLaw log) (link : ExpLink log exp) {ref : I → R}
    {s : List Ω} {w : Ω → R} {bit : Ω → I → R}
    {n t K H A B D h : R}
    (sp : Sparse L idx k K H) (hs : sizeR idx ≤ A*n)
    (hK : 0 < K) (hH : 0 < H) (hA : 0 < A) (hB : 1 ≤ B) (hD : 0 < D)
    (hn : 0 < n) (ht : 0 ≤ t) (hw : ∀ ω, 0 ≤ w ω)
    (hbit : ∀ ω i, bit ω i = 0 ∨ bit ω i = 1)
    (href : ∀ i, 0 < ref i ∧ ref i ≤ 1)
    (all : EveryFamily log s w bit ref idx k B D n h)
    (cut : 2*constant8 K H A B D*h ≤ t*t) :
    tailMass s w (fun ω => observe n L (bit ω) - observe n L ref) t ≤
      2 * exp (-(n*t*t)/(2*constant8 K H A B D)) := by
  let d := fun ω => observe n L (bit ω) - observe n L ref
  let plus := fun ω => decide (t ≤ d ω)
  let minus := fun ω => decide (t ≤ -(d ω))
  have cov (ω : Ω) : decide (t ≤ mag (d ω)) = true → plus ω = true ∨ minus ω = true := by
    simp only [plus, minus, decide_eq_true_eq, mag]
    split <;> grind
  have hi := oneTail law link sp hs hK hH hA hB hD hn ht hw hbit href all cut plus
    (.inl (by
      intro ω he
      exact of_decide_eq_true (List.mem_filter.mp he).2))
  have lo := oneTail law link sp hs hK hH hA hB hD hn ht hw hbit href all cut minus
    (.inr (by
      intro ω he
      have ha : t ≤ -(d ω) := of_decide_eq_true (List.mem_filter.mp he).2
      unfold d at ha; grind))
  have hh := unionMass s w hw _ plus minus cov
  change addUp (s.filter (fun ω => decide (t ≤ mag (d ω)))) w ≤ _
  apply le_trans hh
  grind
end G2

end

section
-- G2/Markers.lean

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

end

section
-- G2/Exposure.lean
/- Connect the history space in the entropy calculation to an actual
   owner experiment. The pushforward is stated on individual histories.
   Neither a test probability nor a common sampling factor is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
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

variable {sol : List Ω} {w : Ω → R} {bit : Ω → I → R} {i : I} {a r : R}

namespace History

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem seenProd (h : History sol w bit i a r) (ω : Ω) (x : h.T)
    (D : List I) (hd : i ∉ D) :
    word (h.seen (h.trace ω x)) D =
    word (bit ω) D *
      word (fun z => (h.ord ω).earlier x (some z)) (D.map (h.slot ω)) := by
  induction D with
  | nil => simp only [word, List.map_nil]; grind
  | cons j D ih =>
    have hji : j ≠ i := by intro e; apply hd; simp [e]
    have sub : i ∉ D := fun he => hd (List.mem_cons_of_mem _ he)
    rw [word, ih sub, word, List.map_cons, word, h.observation ω x j hji]
    grind

variable [DecidableLE R]

def tested (h : History sol w bit i a r) (D : List I) (j : h.J) :=
  decide (1 ≤ word (h.seen j) D)

theorem agree (h : History sol w bit i a r) (D : List I)
    (hd : i ∉ D) (m : Bool) :
    event h.states (h.dist m) (h.tested D) =
      Stage.condEvent sol w bit h.ord h.slot i D m := by
  have eq : event h.states (h.dist m) (h.tested D) =
      addUp h.states (fun j => h.dist m j * word (h.seen j) D) := by
    unfold event tested
    apply sumEq
    intro j
    rcases word01 (h.boolean j) D with h0|h1
    · rw [h0]; simp only [decide_eq_true_eq]; split <;> grind
    · rw [h1]; simp only [decide_eq_true_eq]; split <;> grind
  rw [eq,h.push m (fun j => word (h.seen j) D)]
  unfold Stage.condEvent
  congr 1
  apply sumEq
  intro ω
  unfold Stage.raw
  rw [← sumScale, ← sumScale]
  apply sumEq
  intro x
  rw [h.seenProd ω x D hd]
  grind

theorem tests (h : History sol w bit i a r) {k : Nat} {B : R}
    (hn : addUp sol w = 1) (hv : 0 < joint sol w bit [i])
    (ha : 2 ≤ a) (hr : a ≤ 3*r) (hr' : r < a) (hk : 6 * num k ≤ a)
    (hB : 0 ≤ B) (hβ : 1 ≤ B * beta k) :
    Tests (joint sol w bit) i k B h.states (h.dist true) (h.dist false) := by
  letI : DecidableEq h.O := h.dec
  intro D nd len
  obtain ⟨floor,ep,eq⟩ :=
    owner_tests h.ord h.slot i D hn hv ha hr hr' hk (by omega) nd h.inj
  have hd := (List.nodup_cons.mp nd).1
  refine ⟨h.tested D, factor a r D.length, ?_, ?_, ?_, ?_⟩
  · have := beta_pos (R:=R) k; grind
  · exact le_trans hβ (mul_le_mul_of_nonneg_left floor hB)
  · rw [h.agree D hd true]; exact ep
  · rw [h.agree D hd false]; exact eq
end History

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

theorem families {log : R → R} {ref : I → R} {idx : List I} {k : Nat}
    {B D n h : R} (hB : 1 ≤ B) (hβ : 1 ≤ B * beta k)
    (all : OnFamilies log sol w bit ref idx k D n h) :
    EveryFamily log sol w bit ref idx k B D n h := by
  intro E
  dsimp only
  intro hp
  obtain ⟨a,ds,stages,delta,rows,g,ha,hk,hs,sz,pay,fee,each⟩ := all E hp
  refine ⟨a,ds,stages,delta,by grind, hs,sz,pay,
    fun j hj => (each j hj).1, ?_⟩
  intro j hj
  obtain ⟨_,hr,hr',gc,ht⟩ := each j hj
  refine ⟨g j, ?_, ?_⟩
  · intro l hl
    refine ⟨(ht l hl).1, ?_⟩
    intro hv
    obtain ⟨f,pr⟩ := (ht l hl).2 hv
    exact ⟨f.J, f.states, f.dist true, f.dist false,
      f.nn true, f.nn false, f.support, f.unit true, f.unit false,pr,
      f.tests (norm_one hp rfl) hv ha hr hr' hk (by grind) hβ⟩
  · rw [sumPlus]
    grind
end G2

end

section
-- G2/Uniform.lean
/- The concentration conclusion for one list, and a bound on the actual
   union event for any finite list of lists. No independence is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
namespace G2
variable {R I Ω J : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

open Marker

def powN (x : R) : Nat → R
  | 0 => 1
  | l+1 => powN x l * x

theorem powPos {x : R} (hx : 0 < x) (q : Nat) : 0 < powN x q := by
  induction q with
  | zero => rw [powN]; grind
  | succ q ih => exact mul_pos ih hx

theorem powOne {x : R} (hx : 1 ≤ x) (q : Nat) : 1 ≤ powN x q := by
  induction q with
  | zero => rw [powN]; grind
  | succ q ih =>
    have := mul_le_mul_of_nonneg_right ih (show 0 ≤ x by grind)
    rw [powN]; grind

theorem betaExact (k : Nat) : powN (6:R) k * beta k = 1 := by
  induction k with
  | zero => rw [beta,powN]; grind
  | succ k ih =>
    rw [powN]
    calc
      _ = powN (6:R) k * (6 * beta (k+1)) := by grind
      _ = 1 := by rw [beta_step,ih]

theorem logMul {log : R → R} (law : LogLaw log) {x y : R}
    (hx : 0 < x) (hy : 0 < y) : log (x*y) = log x + log y := by
  have he : x*y/y = x := by
    have e := clearDen (x*y) hy
    apply le_antisymm <;> apply (mul_le_mul_iff_of_pos_right hy).mp <;> grind
  have h := law.quot (x*y) y (mul_pos hx hy) hy
  rw [he] at h; grind

theorem logPow {log : R → R} (law : LogLaw log) {x : R}
    (hx : 0 < x) (q : Nat) : log (powN x q) = num q * log x := by
  induction q with
  | zero =>
    have hh := logMul law (show (0:R)<1 by grind) (show (0:R)<1 by grind)
    rw [show (1:R)*1 = 1 by grind] at hh
    rw [powN, num]; grind
  | succ q ih =>
    rw [powN, logMul law (powPos hx q) hx, ih, num]
    grind

theorem logNonpos {log : R → R} (law : LogLaw log) {x : R}
    (hx : 0 < x) (h : log x ≤ 0) : x ≤ 1 := by
  have hv := clearDen 1 hx
  have hi : 0 < 1 / x := by
    apply (mul_lt_mul_iff_of_pos_right hx).mp
    rw [hv]; grind
  have hz : log 1 = 0 := by
    have hh := logPow law hx 0
    rw [powN, num] at hh; grind
  have hm := law.tangent (1/x) hi
  rw [law.quot 1 x (by grind) hx, hz] at hm
  have hh := mul_le_mul_of_nonneg_right hm (le_of_lt hx)
  have := mul_le_mul_of_nonneg_right h (le_of_lt hx)
  grind

/-- Elementary domination by any fixed inverse polynomial. q+4 will be
    4(d+1), y the positive (q+4)-th root of n and t = 1/y. -/
theorem inversePower {log exp : R → R} (law : LogLaw log) (pos : ∀ x, 0 < exp x)
    (inv : ∀ x, log (exp x) = x)
    {C n t y : R} {m q : Nat} (hc : 0 < C) (hy : 1 ≤ y)
    (hn : n = powN y (q+4)) (ht : t*y = 1)
    (large : 2*C*num m*num (q+4) ≤ y) :
    powN n m * exp (-(n*t*t)/(2*C)) ≤ 1 := by
  have py : 0 < y := by grind
  have pn : 0 < n := hn.symm ▸ powPos py (q+4)
  apply logNonpos law (mul_pos (powPos pn m) (pos _))
  rw [logMul law (powPos pn m) (pos _), inv, logPow law pn]
  have ln : log n = num (q+4)*log y := by rw [hn,logPow law py]
  have hh : 0 < 2*C := by grind
  have mu := mul_nonneg (num_nonneg (R:=R) m) (num_nonneg (q+4))
  have a := mul_le_mul_of_nonneg_left (show log y ≤ y by have := law.tangent y py; grind)
    (mul_nonneg (le_of_lt hh) mu)
  have b := mul_le_mul_of_nonneg_right large (le_of_lt py)
  have e : n*t*t = powN y q * (y*y) := by
    rw [hn,powN,powN,powN,powN]
    calc
      _ = powN y q * (y*y) * (t*y)*(t*y) := by grind
      _ = _ := by rw [ht]; grind
  have c := mul_le_mul_of_nonneg_right (powOne hy q) (sq0 y)
  have z := clearDen (-(n*t*t)) hh
  apply (mul_le_mul_iff_of_pos_right hh).mp
  rw [ln]
  grind

variable [DecidableLE R] [DecidableEq I]

def fails (n t : R) (bit : Ω → I → R) (ref : I → R)
    (L : List (R × List I)) (ω : Ω) : Bool :=
  decide (t ≤ mag (observe n L (bit ω) - observe n L ref))

def failure (n t : R) (s : List Ω) (w : Ω → R) (bit : Ω → I → R) (ref : I → R)
    (batch : List (List (R × List I))) :=
  addUp (s.filter (fun ω => batch.any (fun L => fails n t bit ref L ω))) w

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

variable {log exp : R → R} {s : List Ω} {w : Ω → R} {bit : Ω → I → R}
  {ref : I → R} {k : Nat} {K H A B D n h t : R}

/-- The single-list theorem starting from the entropy costs and
    exchangeable order model, not the marker identities. -/
theorem lemma8Exposure (cfg : Setting log exp s w bit ref k K H A B D n)
    {L : List (R × List I)}
    (data : Admissible log s w bit ref k K H A D n h L)
    (ht : 0 ≤ t) (cut : 2*constant8 K H A B D*h ≤ t*t) :
    tailMass s w (fun ω => observe n L (bit ω) - observe n L ref) t ≤
      2 * exp (-(n*t*t)/(2*constant8 K H A B D)) := by
  obtain ⟨idx,sp,hs,all⟩ := data
  exact lemma8 cfg.law cfg.link sp hs cfg.coeff cfg.times cfg.labels cfg.invBound
    cfg.cost cfg.positive ht cfg.nn cfg.boolean cfg.reference
    (families cfg.invBound cfg.factor all) cut

theorem batch8 (cfg : Setting log exp s w bit ref k K H A B D n)
    (batch : List (List (R × List I)))
    (data : ∀ L ∈ batch, Admissible log s w bit ref k K H A D n h L)
    (ht : 0 ≤ t) (cut : 2*constant8 K H A B D*h ≤ t*t) :
    failure n t s w bit ref batch ≤
      sizeR batch * (2 * exp (-(n*t*t)/(2*constant8 K H A B D))) := by
  induction batch with
  | nil =>
    have none : s.filter (fun _ => false) = [] := by simp
    simp only [failure, List.any_nil, sizeR, addUp, none]
    grind
  | cons L l ih =>
    have h1 := lemma8Exposure cfg (data L (by simp)) ht cut
    have h2 := ih (fun L hL => data L (List.mem_cons_of_mem _ hL))
    have c := unionMass s w cfg.nn
      (fun ω => (L::l).any (fun u => fails n t bit ref u ω))
      (fails n t bit ref L)
      (fun ω => l.any (fun u => fails n t bit ref u ω))
      (by intro ω; simp)
    apply le_trans c
    change tailMass s w (fun ω => observe n L (bit ω) - observe n L ref) t +
      failure n t s w bit ref l ≤ _
    have hz : sizeR (R:=R) (L::l) = 1+sizeR l := rfl
    rw [hz]
    grind

/-- Polynomially many lists, with a threshold and a conclusion in
    multiplication form so no asymptotic types or real roots are implicit.
    Use q=4*d, k=2*d, y=n^(1/(q+4)), t=1/y, h=t^4, m sufficiently large. -/
theorem lemma8Polynomial (cfg : Setting log exp s w bit ref k K H A B D n)
    (pos : ∀ x, 0 < exp x) (inv : ∀ x, log (exp x) = x)
    (batch : List (List (R × List I)))
    (data : ∀ L ∈ batch, Admissible log s w bit ref k K H A D n (t*t*(t*t)) L)
    {m q b : Nat} {y : R} (hy : 1 ≤ y) (hn : n = powN y (q+4))
    (ht : t*y = 1) (threshold : 2*constant8 K H A B D ≤ y)
    (large : 2*constant8 K H A B D*num m*num (q+4) ≤ y)
    (poly : 2*sizeR batch * powN n b ≤ powN n m) :
    powN n b * failure n t s w bit ref batch ≤ 1 := by
  have hc := constPos cfg.coeff cfg.times cfg.labels cfg.invBound cfg.cost
  have pt : 0 ≤ t := by
    apply (mul_le_mul_iff_of_pos_right (show 0 < y by grind)).mp
    grind
  have cut : 2*constant8 K H A B D*(t*t*(t*t)) ≤ t*t := by
    have hh2 := mul_le_mul_of_nonneg_left hy (show 0 ≤ y by grind)
    have h3 := mul_le_mul_of_nonneg_right (show 2*constant8 K H A B D ≤ y*y by grind)
      (sq0 (t*t))
    have eq : y*y*(t*t*(t*t)) = t*t := by
      calc
        _ = (t*y)*(t*y)*(t*t) := by grind
        _ = _ := by rw [ht]; grind
    grind
  have u := batch8 cfg batch data pt cut
  have v := inversePower cfg.law pos inv hc hy hn ht large
  have a1 := mul_le_mul_of_nonneg_left u (le_of_lt (powPos cfg.positive b))
  have a2 := mul_le_mul_of_nonneg_right poly (le_of_lt (pos (-(n*t*t)/(2*constant8 K H A B D))))
  apply le_trans a1
  apply le_trans _ v
  grind

end G2

end

section
-- G2/Queens.lean
/- Integer geometry of the ordinary (non-toroidal) board.  No library
   for the real numbers is required for these bounds. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace G2.Queens

def total : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k+1, f => total k f + f k

theorem agree (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) :
    total n f = total n g := by
  induction n with
  | zero => rfl
  | succ k ih => rw [total,total, h k (by omega), ih (fun i hi => h i (by omega))]

theorem sumLe (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i ≤ g i) :
    total n f ≤ total n g := by
  induction n with
  | zero => exact Int.le_refl _
  | succ k ih =>
    rw [total,total]
    have := h k (by omega)
    have := ih (fun i hi => h i (by omega))
    omega

theorem const (n : Nat) (x : Int) :
    total n (fun _ => x) = n*x := by
  induction n with
  | zero => simp [total]
  | succ k ih => rw [total, ih, Int.natCast_succ]; grind

theorem difference (n : Nat) (f g : Nat → Int) :
    total n (fun i => f i - g i) = total n f - total n g := by
  induction n with
  | zero => simp [total]
  | succ k ih => rw [total, total, total, ih]; omega

theorem scale (n : Nat) (x : Int) (f : Nat → Int) :
    total n (fun i => x * f i) = x * total n f := by
  induction n with
  | zero => simp [total]
  | succ k ih => rw [total, total, ih]; grind

theorem parts (r s : Nat) (f : Nat → Int) :
    total (r+s) f = total r f + total s (fun i => f (i+r)) := by
  induction s with
  | zero => simp [total]
  | succ s ih =>
    rw [Nat.add_succ, total, ih, total, Nat.add_comm s r]
    omega

/-- Four bands of equal width. The central 0 to 3 positions have value zero. -/
def a (n i : Nat) : Int :=
  let m := n / 4
  if i < m then 1 else if i < 2*m then -1 else
  if i < n-2*m then 0 else if i < n-m then -1 else 1

def level (n i : Nat) : Int :=
  let m := n / 4
  if i < m then 0 else if i < 2*m then 1 else
  if i < n-2*m then 2 else if i < n-m then 3 else 4

def first (n x : Nat) : Int :=
  let m : Int := (n/4 : Nat)
  if (x : Int) ≤ m then x else if (x : Int) ≤ 2*m then 2*m-x else
  if (x : Int) ≤ (n:Int)-2*m then 0 else
  if (x : Int) ≤ (n:Int)-m then (n:Int)-2*m-x else (x:Int)-n

def second (n x : Nat) : Int :=
  let m : Int := (n/4 : Nat)
  if (x : Int) ≤ 2*m then x else
  if (x : Int) ≤ (n:Int)-2*m then 2*m else (x:Int)-n+4*m

theorem moments (n x : Nat) (hx : x ≤ n) :
    total x (a n) = first n x ∧ total x (fun i => a n i * a n i) = second n x := by
  induction x with
  | zero =>
    simp only [total,first,second]
    split <;> split <;> omega
  | succ x ih =>
    obtain ⟨h1,h2⟩ := ih (by omega)
    rw [total,total,h1,h2]
    constructor
    · simp only [first,a]; repeat' first | omega | split
    · simp only [second,a]; repeat' first | omega | split

theorem totals (n : Nat) :
    total n (a n) = 0 ∧ total n (fun i => a n i * a n i) = 4*(n/4 : Nat) := by
  obtain ⟨h1,h2⟩ := moments n n (by omega)
  rw [h1,h2]
  constructor
  · simp only [first]; repeat' first | omega | split
  · simp only [second]; repeat' first | omega | split

theorem reflect (n i : Nat) (hi : i < n) : a n (n-1-i) = a n i := by
  simp only [a]; repeat' first | omega | split

theorem levelBox (n i : Nat) : 0 ≤ level n i ∧ level n i ≤ 4 := by
  simp only [level]; repeat' first | omega | split

theorem atMostOne (n i : Nat) : a n i * a n i ≤ 1 := by
  simp only [a]; repeat' first | decide | split

theorem stepLoss (n i j : Nat) (h : i ≤ j) :
    a n i * a n i - 2 * (level n j - level n i) ≤ a n i * a n j := by
  simp only [a,level]
  repeat' first | omega | split

theorem drift (n h : Nat) (hh : h ≤ n) :
    total (n-h) (fun i => level n (i+h) - level n i) ≤ 4*(h:Int) := by
  rw [difference]
  have u := parts h (n-h) (level n)
  have v := parts (n-h) h (level n)
  rw [Nat.add_sub_of_le hh] at u
  rw [Nat.sub_add_cancel hh] at v
  have p := sumLe h (fun _ => 0) (level n) (fun i _ => (levelBox n i).1)
  have q := sumLe h (fun i => level n (i+(n-h))) (fun _ => 4)
    (fun i _ => (levelBox n _).2)
  rw [const] at p
  rw [const] at q
  omega

theorem corr (n h : Nat) (hh : h ≤ n) :
    4*((n/4 : Nat) : Int)-9*h ≤ total (n-h) (fun i => a n i * a n (i+h)) := by
  have u := parts (n-h) h (fun i => a n i * a n i)
  rw [Nat.sub_add_cancel hh, (totals n).2] at u
  have v := sumLe h (fun i => a n (i+(n-h))*a n (i+(n-h))) (fun _ => 1)
    (fun i _ => atMostOne n _)
  rw [const] at v
  have r := sumLe (n-h) (fun i => a n i*a n i - 2*(level n (i+h)-level n i))
    (fun i => a n i * a n (i+h)) (fun i _ => stepLoss n i _ (by omega))
  rw [difference, scale] at r
  have := drift n h hh
  omega

/-- The witness is W i j = weight n i j / (16 n). -/
def weight (n i j : Nat) : Int := 16 - a n i * a n j

theorem symm (n i j : Nat) : weight n i j = weight n j i := by
  unfold weight; grind

theorem entry (n i j : Nat) : 15 ≤ weight n i j ∧ weight n i j ≤ 17 := by
  simp only [weight,a]; repeat' first | decide | split

theorem axes (n i : Nat) :
    total n (weight n i) = 16*(n:Int) ∧ total n (fun j => weight n j i) = 16*(n:Int) := by
  have c := agree n (fun j => weight n j i) (weight n i) (fun j _ => symm n j i)
  rw [c]
  suffices hh : total n (weight n i) = 16*(n:Int) from ⟨hh,hh⟩
  change total n (fun j => 16 - a n i * a n j) = _
  rw [difference,const,scale,(totals n).1]; grind

theorem diag (n h : Nat) (hn : 4 ≤ n) (hh : h ≤ n) :
    2 * total (n-h) (fun i => weight n i (i+h)) ≤ 31*(n:Int) := by
  unfold weight
  rw [difference,const]
  have := corr n h hh
  omega

/-- Transposition and reflection generate the four diagonal orientations. -/
theorem witness (n : Nat) (hn : 4 ≤ n) :
    (∀ i j, 15 ≤ weight n i j ∧ weight n i j ≤ 17) ∧
    (∀ i, total n (weight n i) = 16*(n:Int) ∧
          total n (fun j => weight n j i) = 16*(n:Int)) ∧
    ∀ h ≤ n, ∀ b c : Bool, 2 * total (n-h) (fun i =>
      let x := if b then i+h else i
      let y := if b then i else i+h
      weight n x (if c then n-1-y else y)) ≤ 31*(n:Int) := by
  refine ⟨entry n, axes n, ?_⟩
  intro h hh b c
  have e : total (n-h) (fun i =>
      let x := if b then i+h else i
      let y := if b then i else i+h
      weight n x (if c then n-1-y else y)) =
      total (n-h) (fun i => weight n i (i+h)) := by
    apply agree
    intro i hi
    have r := reflect n i (by omega)
    have s := reflect n (i+h) (by omega)
    cases b <;> cases c <;> simp only [weight, Bool.false_eq_true, ite_false, ite_true, r,s] <;> grind
  rw [e]
  exact diag n h hn hh
/-- The order on the diagonal class is unrestricted. A fixed integer
    difference, or sum, determines a single offset and orientation.
    "inside" makes the two signs of ordinary integer arithmetic explicit. -/
def along (n h i : Nat) (b c : Bool) : Nat × Nat :=
  let x := if b then i+h else i
  let y := if b then i else i+h
  (x, if c then n-1-y else y)

def label (c : Bool) (x y : Nat) : Int :=
  if c then (y:Int)+x else (y:Int)-x

theorem onClass (n : Nat) (c : Bool) (l : Int)
    (existsCell : ∃ x y, x < n ∧ y < n ∧ label c x y = l) :
    ∃ (h : Nat) (b : Bool), h < n ∧
      (∀ x y, (x < n ∧ y < n ∧ label c x y = l) ↔
         ∃ i < n-h, along n h i b c = (x,y)) ∧
      (∀ i j, i < n-h → j < n-h → along n h i b c = along n h j b c → i = j) := by
  obtain ⟨x₀,y₀,hx,hy,e⟩ := existsCell
  have orient (h : Nat) (b : Bool) (hh : h < n)
      (orient : (if c then ((n:Int)-1-y₀) else (y₀:Int))-x₀ =
        if b then -(h:Int) else (h:Int)) :
      (∀ x y, (x < n ∧ y < n ∧ label c x y = l) ↔
         ∃ i < n-h, along n h i b c = (x,y)) ∧
      (∀ i j, i < n-h → j < n-h → along n h i b c = along n h j b c → i = j) := by
    constructor
    · intro x y
      constructor
      · rintro ⟨a,d,f⟩
        refine ⟨if b then (if c then n-1-y else y) else x, ?_, ?_⟩
        · cases b <;> cases c <;> simp [label] at * <;> omega
        · cases b <;> cases c <;> simp [along,label] at * <;> omega
      · rintro ⟨i,u,v⟩
        cases b <;> cases c <;> simp [along,label] at * <;> omega
    · intro i j _ _ he
      cases b <;> cases c <;> simp [along] at he <;> omega
  let z := if c then n-1-y₀ else y₀
  by_cases a : x₀ ≤ z
  · have hh : z-x₀ < n := by unfold z; split <;> omega
    exact ⟨z-x₀,false,hh,orient _ _ hh (by unfold z at *; cases c <;> simp at * <;> omega)⟩
  · have hh : x₀-z < n := by omega
    exact ⟨x₀-z,true,hh,orient _ _ hh (by unfold z at *; cases c <;> simp at * <;> omega)⟩

theorem diagonalClass (n : Nat) (hn : 4 ≤ n) (c : Bool) (l : Int)
    (nonempty : ∃ x y, x < n ∧ y < n ∧ label c x y = l) :
    ∃ (h : Nat) (b : Bool), h < n ∧
      (∀ x y, (x < n ∧ y < n ∧ label c x y = l) ↔
         ∃ i < n-h, along n h i b c = (x,y)) ∧
      (∀ i j, i < n-h → j < n-h → along n h i b c = along n h j b c → i = j) ∧
      2 * total (n-h) (fun i =>
        weight n (along n h i b c).1 (along n h i b c).2) ≤ 31*(n:Int) := by
  obtain ⟨h,b,hs,eq,one⟩ := onClass n c l nonempty
  exact ⟨h,b,hs,eq,one,(witness n hn).2.2 h (by omega) b c⟩

end G2.Queens

end

section
-- G2/Endpoint.lean
/- The endpoint spectral implication over a linearly ordered field.
   The Hessian gap is a hypothesis, the centred contraction is a conclusion.
   The lists are the row and column index sets (same index type). -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
namespace G2.Endpoint
variable {R I : Type} [Field R]
def sq (s : List I) (x : I → R) : R := addUp s (fun i => x i*x i)
def act (s : List I) (p : I → I → R) (x : I → R) (i : I) : R :=
  addUp s (fun j => p i j * x j)
def block (s : List I) (p : I → I → R) (u v : I → R) : R :=
  sq s u + sq s v + 2 * addUp s (fun i => u i * act s p v i)
def gap [LE R] (s : List I) (p : I → I → R) (δ : R) : Prop :=
  ∀ u v, addUp s u = addUp s v → δ * (sq s u + sq s v) ≤ block s p u v

theorem preserves (s : List I) (p : I → I → R)
    (col : ∀ j, addUp s (fun i => p i j) = 1) (x : I → R) :
    addUp s (act s p x) = addUp s x := by
  unfold act
  rw [swap s s (fun i j => p i j * x j)]
  apply sumEq
  intro j
  rw [sumScaleR, col]
  grind

theorem scaledSq (s : List I) (x : I → R) (c : R) :
    sq s (fun i => c * x i) = (c*c) * sq s x := by
  unfold sq
  rw [← sumScale]
  apply sumEq
  intro i
  grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem squares (s : List I) (a : R) : 0 ≤ addUp s (fun _ => a*a) := by
  induction s with
  | nil => simp only [addUp]; grind
  | cons i l ih =>
    have := sq_nonneg (a:=a)
    simp only [addUp]
    grind

theorem test (s : List I) (p : I → I → R)
    (col : ∀ j, addUp s (fun i => p i j) = 1)
    (δ : R) (lt : δ < 1) (bound : gap s p δ)
    (x : I → R) (hx : addUp s x = 0) :
    sq s (act s p x) ≤ ((1-δ)*(1-δ))*sq s x := by
  let c := -(1-δ)
  have hc : addUp s (act s p x) = addUp s (fun j => c*x j) := by
    rw [preserves s p col, sumScale, hx]
    grind
  have mixed : addUp s (fun i => act s p x i * act s p (fun j => c*x j) i)
      = c * sq s (act s p x) := by
    unfold sq
    rw [← sumScale]
    apply sumEq
    intro i
    have sc : act s p (fun j => c*x j) i = c * act s p x i := by
      unfold act
      rw [← sumScale]
      apply sumEq
      intro j
      grind
    rw [sc]
    grind
  have h := bound _ _ hc
  unfold block at h
  rw [mixed, scaledSq] at h
  apply (mul_le_mul_iff_of_pos_left (show 0 < 1-δ by grind)).mp
  unfold c at h
  grind

theorem subtractMean (s : List I) (t : R) (ht : addUp s (fun _ => t) = 1)
    (x : I → R) : addUp s (fun i => x i - t * addUp s x) = 0 ∧
    sq s (fun i => x i - t * addUp s x) ≤ sq s x := by
  have mass : addUp s (fun _ => t * addUp s x) = addUp s x := by
    rw [sumScaleR, ht]
    grind
  constructor
  · rw [sumMinus,mass]
    grind
  · let a := t * addUp s x
    have e : sq s (fun i => x i - a) =
        sq s x - 2*a*addUp s x + addUp s (fun _ => a*a) := by
      unfold sq
      rw [← sumScale, ← sumMinus, ← sumPlus]
      apply sumEq
      intro i
      grind
    have ha : addUp s (fun _ => a*a) = addUp s x * a := by
      rw [sumScaleR,show addUp s (fun _ => a) = addUp s x from mass]
    have hn := squares s a
    rw [e]
    grind

theorem contraction (s : List I) (t : R) (ht : addUp s (fun _ => t) = 1)
    (p : I → I → R) (row : ∀ i, addUp s (p i) = 1)
    (col : ∀ j, addUp s (fun i => p i j) = 1)
    (δ : R) (lt : δ < 1) (bound : gap s p δ) (x : I → R) :
    sq s (act s (fun i j => p i j - t) x) ≤ (1-δ)*(1-δ) * sq s x := by
  let y := fun i => x i - t * addUp s x
  have cent : act s (fun i j => p i j - t) x = act s p y := by
    funext i
    unfold act y
    have h : addUp s (fun j => p i j * (t * addUp s x)) =
        addUp s (fun j => t * x j) := by
      rw [sumScaleR,row,sumScale]
      grind
    calc
      _ = addUp s (fun j => p i j * x j - t * x j) := by apply sumEq; intro j; grind
      _ = addUp s (fun j => p i j * x j - p i j * (t * addUp s x)) := by
        rw [sumMinus,sumMinus,h]
      _ = _ := by apply sumEq; intro j; grind
  obtain ⟨hy,hq⟩ := subtractMean s t ht x
  rw [cent]
  have h := test s p col δ lt bound y hy
  have hr := mul_le_mul_of_nonneg_left hq (mul_nonneg (show 0 ≤ 1-δ by grind)
                                                     (show 0 ≤ 1-δ by grind))
  exact le_trans h hr
end G2.Endpoint

end

section
-- G2/Limit.lean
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

theorem weightedGap {Q W F S a u h : R} (data : TransferAt Q W F S a u h) :
    mag ((Q-F)*u) ≤ 3*h*F := by
  obtain ⟨fp,hw,ha,aa,uu,_⟩ := data
  have f0 := le_of_lt fp
  obtain ⟨e1,e2⟩ := twoSides.mp ha
  obtain ⟨a1,a2⟩ := twoSides.mp aa
  obtain ⟨u1,u2⟩ := twoSides.mp uu
  have := mul_le_mul_of_nonneg_right a1 f0
  have := mul_le_mul_of_nonneg_right a2 f0
  have := mul_le_mul_of_nonneg_right u1 f0
  have := mul_le_mul_of_nonneg_right u2 f0
  rw [hw] at e1 e2
  apply twoSides.mpr
  grind

theorem finiteError {Q W F S a u h : R} (data : TransferAt Q W F S a u h)
    (small : 2*h ≤ 1) : 0 < S ∧ mag (Q-S) ≤ 14*h*mag S := by
  have fp := data.pos
  have h0 := le_trans (positive (1-u)) data.goodU
  obtain ⟨_,u2⟩ := twoSides.mp data.goodU
  have gap := weightedGap data
  have half : 1 ≤ 2*u := by grind
  have fh := mul_le_mul_of_nonneg_right small (le_of_lt fp)
  obtain ⟨s1,s2⟩ := twoSides.mp data.surrogate
  have fs : F ≤ 2*S := by grind
  have sp : 0 < S := by grind
  have mid : mag (Q-F) ≤ 6*h*F := by
    obtain ⟨e1,e2⟩ := twoSides.mp gap
    apply twoSides.mpr
    by_cases sign : 0 ≤ Q-F
    · have := mul_le_mul_of_nonneg_left half sign
      grind
    · have := mul_le_mul_of_nonneg_left half (show 0 ≤ F-Q by grind)
      grind
  refine ⟨sp, ?_⟩
  have := mul_le_mul_of_nonneg_left fs h0
  have sides := twoSides.mp mid
  rw [show mag S = S by simp [mag,le_of_lt sp]]
  apply twoSides.mpr
  grind

omit [DecidableLE R] in
theorem scaledTolerance (ε c : R) (he : 0 < ε) (hc : 0 < c) :
    ∃ t : R, 0 < t ∧ c*t = ε := by
  refine ⟨ε/c, ?_⟩
  have ht : c*(ε/c) = ε := by
    rw [Field.div_eq_mul_inv]
    calc
      _ = ε*(c*c⁻¹) := by grind
      _ = ε := by rw [Field.mul_inv_cancel (show c ≠ 0 by grind)]; grind
  refine ⟨?_, ht⟩
  apply (mul_lt_mul_iff_of_pos_left hc).mp
  rw [ht]
  grind

theorem transfer {Q W F S a u h : Nat → R} (small : Vanishes h)
    (data : ∃ N : Nat, ∀ n : Nat, N ≤ n →
      TransferAt (Q n) (W n) (F n) (S n) (a n) (u n) (h n)) :
    RelativeAtInfinity Q S := by
  intro ε he
  obtain ⟨x,hx,cx⟩ := scaledTolerance (1:R) 2 (by grind) (by grind)
  obtain ⟨y,hy,cy⟩ := scaledTolerance ε 14 he (by grind)
  obtain ⟨i,hi⟩ := small x hx
  obtain ⟨j,hj⟩ := small y hy
  obtain ⟨k,hk⟩ := data
  refine ⟨i+j+k, ?_⟩
  intro n hn
  have h1 := (twoSides.mp (hi n (by omega))).2
  have h2 := (twoSides.mp (hj n (by omega))).2
  have lim : 2*h n ≤ 1 := by grind
  have scale : 14*h n ≤ ε := by grind
  exact le_trans (finiteError (hk n (by omega)) lim).2
    (mul_le_mul_of_nonneg_right scale (positive (S n)))

end G2.Limit

end

section
-- G2/Envelope.lean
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

omit [DecidableLE R] in
theorem factors {e b E c t : R} (ex : E ≤ 1+c)
    (he : 0 ≤ e ∧ e ≤ t) (hb : 0 ≤ b ∧ b ≤ t)
    (hc : 0 ≤ c ∧ c ≤ t) (ht : 0 ≤ t ∧ t ≤ 1) :
    1-2*t ≤ (1-e)*(1-b) ∧ (1+e)*E ≤ 1+3*t := by
  constructor
  · have := mul_nonneg he.1 hb.1
    grind
  · have := mul_le_mul_of_nonneg_left ex (show 0 ≤ 1+e by grind)
    have := mul_le_mul_of_nonneg_left (show c ≤ 1 by grind) he.1
    grind

theorem toTransfer {Q W F S a u e b E c t : R}
    (d : Sandwich Q W F S a u e b E c t) :
    Limit.TransferAt Q W F S a u (3*t) := by
  have ht := d.size.1
  have fp := le_of_lt d.pos
  have f := mul_nonneg d.prob.1 fp
  have inc : t ≤ 3*t := by grind
  refine ⟨d.pos, d.actual, ?_, le_trans d.goodA inc, le_trans d.goodU inc,
    le_trans d.surrogate (mul_le_mul_of_nonneg_right inc fp)⟩
  obtain ⟨low,high⟩ := factors d.excess d.terminal d.accumulated d.surplus d.size
  have lo := mul_le_mul_of_nonneg_right low f
  have hi := mul_le_mul_of_nonneg_right high f
  have bound := mul_le_mul_of_nonneg_left d.prob.2 (mul_nonneg ht fp)
  have := mul_nonneg ht fp
  have l := d.lower
  have r := d.upper
  apply twoSides.mpr
  grind

theorem finiteError {Q W F S a u e b E c t : R}
    (d : Sandwich Q W F S a u e b E c t) (small : 6*t ≤ 1) :
    0 < S ∧ mag (Q-S) ≤ 42*t*mag S := by
  have h := Limit.finiteError (toTransfer d) (by grind)
  rw [show 42*t = 14*(3*t) by grind]
  exact h

theorem transfer {Q W F S a u e b E c t : Nat → R} (small : Limit.Vanishes t)
    (data : ∃ N : Nat, ∀ n : Nat, N ≤ n →
      Sandwich (Q n) (W n) (F n) (S n) (a n) (u n) (e n) (b n) (E n) (c n) (t n)) :
    Limit.RelativeAtInfinity Q S := by
  have triple : Limit.Vanishes (fun n => 3*t n) := by
    intro ε he
    obtain ⟨x,hx,cx⟩ := Limit.scaledTolerance ε 3 he (by grind)
    obtain ⟨i,hi⟩ := small x hx
    refine ⟨i, ?_⟩
    intro n hn
    obtain ⟨h1,h2⟩ := twoSides.mp (hi n hn)
    apply twoSides.mpr
    grind
  apply Limit.transfer (W := W) (F := F) (a := a) (u := u) triple
  obtain ⟨k,hk⟩ := data
  exact ⟨k, fun n hn => toTransfer (hk n hn)⟩

end G2.Envelope

end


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
