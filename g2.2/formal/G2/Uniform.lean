import G2.Exposure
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
