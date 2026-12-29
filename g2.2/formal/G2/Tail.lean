import G2.Middle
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
