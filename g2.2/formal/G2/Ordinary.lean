import G2.Queens

/- The board in Green 97 uses permutation graphs and integer diagonals.
   These statements apply to arbitrary maps, so a permutation is used
   through its underlying function. Its column condition is separate. -/
set_option autoImplicit false
namespace G2.Ordinary
open G2.Queens
variable {n : Nat}

/-- The two axes and the two diagonal families are different classes.
    Equality of the integer component is tested only within one class. -/
def line (a : Bool × Bool) (i j : Fin n) : Int :=
  if a.1 then label a.2 i.val j.val
  else if a.2 then (j.val : Int) else (i.val : Int)

/-- Two distinct squares cannot share two distinct classes. -/
theorem linearity (i j r s : Fin n) (distinct : (i,j) ≠ (r,s))
    (a b : Bool × Bool) (ha : line a i j = line a r s)
    (hb : line b i j = line b r s) : a = b := by
  obtain ⟨x,y⟩ := a
  obtain ⟨u,v⟩ := b
  have hneq : i ≠ r ∨ j ≠ s := by
    by_cases h : i = r
    · exact Or.inr fun e => distinct (by rw [h,e])
    · exact Or.inl h
  cases x <;> cases y <;> cases u <;> cases v <;>
    simp [line, label] at ha hb ⊢ <;> omega

/-- Either order of the coordinates gives exactly the same diagonal
    equality, even though reversing the difference negates the label. -/
theorem orientation (c : Bool) (i j r s : Fin n) :
    label c i.val j.val = label c r.val s.val ↔
    label c j.val i.val = label c s.val r.val := by
  cases c <;> simp [label] <;> omega

/-- A repeated integer diagonal is precisely an attack between two
    different rows. Both equalities use integer casts before subtraction. -/
theorem diagonals_iff (σ : Fin n → Fin n) :
    (Function.Injective (fun i => ((σ i).val : Int) - (i.val : Int)) ∧
     Function.Injective (fun i => ((σ i).val : Int) + (i.val : Int))) ↔
    ∀ i r : Fin n, i ≠ r → ∀ c : Bool,
      label c i.val (σ i).val ≠ label c r.val (σ r).val := by
  constructor
  · rintro ⟨hd,hs⟩ i r hir c h
    cases c
    · exact hir (hd h)
    · exact hir (hs h)
  · intro h
    constructor
    · intro i r e
      exact Classical.byContradiction fun hir => h i r hir false e
    · intro i r e
      exact Classical.byContradiction fun hir => h i r hir true e

/-- For an injective placement the two injectivity conditions are
    equivalent to disjointness of all four classes across rows. -/
theorem placement_iff (σ : Fin n → Fin n) (cols : Function.Injective σ) :
    (Function.Injective (fun i => ((σ i).val : Int) - (i.val : Int)) ∧
     Function.Injective (fun i => ((σ i).val : Int) + (i.val : Int))) ↔
    ∀ i r : Fin n, i ≠ r → ∀ a : Bool × Bool,
      line a i (σ i) ≠ line a r (σ r) := by
  rw [diagonals_iff]
  constructor
  · rintro h i r hir ⟨a,b⟩ eq
    cases a
    · cases b <;> simp [line] at eq
      · exact hir (Fin.ext (by omega))
      · exact hir (cols (Fin.ext (by omega)))
    · exact h i r hir b eq
  · intro h i r hir c
    exact h i r hir (true,c)

/-- Crossing the columns exchanges the two diagonal families. -/
theorem crossing (i j r s : Fin n) (c : Bool) :
    label c i.val s.val = label c r.val j.val ↔
    label (!c) i.val j.val = label (!c) r.val s.val := by
  cases c <;> simp [label] <;> omega

/-- The two-owner obstruction of the thinning argument is impossible
    for ordinary queens. The two crossed squares cannot share a diagonal. -/
theorem noTwoOwners (σ : Fin n → Fin n)
    (hd : Function.Injective (fun i => ((σ i).val : Int) - (i.val : Int)))
    (hs : Function.Injective (fun i => ((σ i).val : Int) + (i.val : Int)))
    (i r : Fin n) (hir : i ≠ r) (c : Bool) :
    label c i.val (σ r).val ≠ label c r.val (σ i).val := by
  intro eq
  exact (diagonals_iff σ).mp ⟨hd,hs⟩ i r hir (!c)
    ((crossing i (σ i) r (σ r) c).mp eq)

/-- Each realized diagonal class on the finite board has exactly the
    offset enumeration and integer weight bound used for feasibility. -/
theorem classWitness (hn : 4 ≤ n) (c : Bool) (i j : Fin n) :
    ∃ (h : Nat) (b : Bool), h < n ∧
      (∀ r s : Fin n, line (true,c) r s = line (true,c) i j ↔
        ∃ t < n-h, along n h t b c = (r.val,s.val)) ∧
      (∀ t u, t < n-h → u < n-h → along n h t b c = along n h u b c → t = u) ∧
      2 * total (n-h) (fun t =>
        weight n (along n h t b c).1 (along n h t b c).2) ≤ 31*(n:Int) := by
  obtain ⟨h,b,hh,eq,inj,cap⟩ := diagonalClass n hn c (label c i.val j.val)
    ⟨i.val,j.val,i.isLt,j.isLt,rfl⟩
  refine ⟨h,b,hh,?_,inj,cap⟩
  intro r s
  rw [← eq r.val s.val]
  exact ⟨fun e => ⟨r.isLt,s.isLt,e⟩, fun e => e.2.2⟩

end G2.Ordinary
