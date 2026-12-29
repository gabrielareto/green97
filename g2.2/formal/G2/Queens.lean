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
