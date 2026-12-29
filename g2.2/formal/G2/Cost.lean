import G2.Pinsker
import G2.Occurrence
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
