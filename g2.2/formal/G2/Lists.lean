import G2.Base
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
