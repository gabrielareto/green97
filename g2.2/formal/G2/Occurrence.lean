import G2.Lists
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
