import Std
/- Ordinary queens. Exact collision and loss contractions for a finite
   list of live cells, before division by its total weight. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Std Lean.Grind
attribute [local instance] Semiring.natCast
namespace Deletion

abbrev Cell := Int × Int
inductive Side where
  | row | col | diff | add
  deriving DecidableEq
open Side
def coord (b : Cell) : Side → Int
  | row => b.1
  | col => b.2
  | diff => b.1 - b.2
  | add => b.1 + b.2

/-- Two label values in different families determine the cell.
    This also shows that distinct cells occupy disjoint ordered pairs. -/
theorem pairUnique {i j : Side} (hne : i ≠ j) {b e : Cell}
    (hi : coord b i = coord e i) (hj : coord b j = coord e j) : b = e := by
  cases i <;> cases j <;> first | exact (hne rfl).elim | (apply Prod.ext <;> simp only [coord] at * <;> omega)

inductive Contact where
  | miss | one (i : Side) | self
  deriving DecidableEq
def contact (b e : Cell) : Contact :=
  if b = e then .self
  else if coord b row = coord e row then .one row
  else if coord b col = coord e col then .one col
  else if coord b diff = coord e diff then .one diff
  else if coord b add = coord e add then .one add
  else .miss

def hit (k : Contact) (i : Side) : Bool :=
  match k with
  | .miss => false
  | .one j => decide (i = j)
  | .self => true

theorem hit_one_iff {b e : Cell} {j : Side} (hne : b ≠ e)
    (hj : coord b j = coord e j) (i : Side) :
    hit (.one j) i = true ↔ coord b i = coord e i := by
  simp [hit]
  constructor
  · intro he; subst i; exact hj
  · intro he; apply Classical.byContradiction; intro h; exact hne (pairUnique h he hj)

theorem hit_iff (b e : Cell) (i : Side) :
    hit (contact b e) i = true ↔ coord b i = coord e i := by
  unfold contact
  split
  · subst e; simp [hit]
  split
  · exact hit_one_iff (by assumption) (by assumption) i
  split
  · exact hit_one_iff (by assumption) (by assumption) i
  split
  · exact hit_one_iff (by assumption) (by assumption) i
  split
  · exact hit_one_iff (by assumption) (by assumption) i
  · cases i <;> simp_all [hit]

def sides : List Side := [row,col,diff,add]
def survivingPairs (k : Contact) : List (Side × Side) :=
  (sides.flatMap fun i => sides.map fun j => (i,j)).filter
    (fun ij => decide (ij.1 ≠ ij.2) && !hit k ij.1 && !hit k ij.2)

theorem six (i : Side) : (survivingPairs (.one i)).length = 6 := by
  cases i <;> rfl

variable {R : Type} [Field R]
def total {α : Type} (f : α → R) : List α → R
  | [] => 0
  | a :: xs => f a + total f xs

def lab (k : Contact) (v : R) (i : Side) : R := if hit k i then v else 0
def four (k : Contact) (v : R) : R :=
  lab k v row + lab k v col + lab k v diff + lab k v add
def same (k : Contact) (v : R) : R := if k = .self then v else 0
def lost (k : Contact) (v : R) : R := if k = .miss then 0 else v
def keepPairLoss (k : Contact) (v : R) (i j : Side) : R :=
  if hit k i || hit k j then 0 else lost k v
def lostNorm (k : Contact) (p : R) : R :=
  if k = .miss then 0 else total (fun _ => (-p)*(-p)) (survivingPairs k)

theorem preciseLoss (k : Contact) (v : R) :
    lost k v = four k v - 3 * same k v := by
  cases k with
  | one t => cases t <;> simp [lost, four, same, lab, hit] <;> grind
  | _ => simp [lost, four, same, lab, hit] <;> grind

theorem precisePair (k : Contact) (v : R) {i j : Side} (h : i ≠ j) :
    keepPairLoss k v i j = four k v - lab k v i - lab k v j - 2*same k v := by
  have hh := preciseLoss k v
  cases k with
  | miss => simp [keepPairLoss, lab, hit, same, lost, four] <;> grind
  | self => simp [keepPairLoss, lab, hit, same, four] <;> grind
  | one t =>
    simp [keepPairLoss, lab, hit, same, lost] at *
    grind

theorem totalConst {α : Type} (p : R) (xs : List α) (h : xs.length = 6) :
    total (fun _ => p) xs = 6*p := by
  have tall (ys : List α) : total (fun _ => p) ys = (ys.length : R)*p := by
    induction ys with
    | nil => simp only [total, List.length_nil, Semiring.natCast_zero]; grind
    | cons a xs ih =>
      simp only [total, ih, List.length_cons, Semiring.natCast_succ]
      grind
  rw [tall, h]; grind

theorem preciseSquare (k : Contact) (v p : R) :
    v * lostNorm k p = 6 * p*p * (four k v - 4*same k v) := by
  have hh := preciseLoss k v
  cases k with
  | miss => simp [lostNorm, same, lost] at *; grind
  | self =>
    rw [show lostNorm .self p = 0 from rfl]
    simp [same, lost] at *; grind
  | one t =>
    simp [lostNorm, same, lost] at *
    rw [totalConst _ _ (six t)]
    grind

/-- The proxy is q minus the loss on a surviving pair, with a special
    correction at the pivot itself. Here q is h - a and h counts hits. -/
theorem proxy (k : Contact) (a : R) {i j : Side} (hne : i ≠ j) :
    lab k (1:R) i + lab k (1:R) j - a =
      (four k 1 - a) - keepPairLoss k 1 i j - 2*same k 1 := by
  rw [precisePair k 1 hne]
  grind

/-- Linearised change divided by the original weight. Only a disjoint
    cell gets rebalanced; a destroyed pair contributes zero. -/
def linearChange (k : Contact) (q : R) (i j : Side) : R :=
  (if k = .miss then q else 0) - keepPairLoss k 1 i j

theorem proxyError (k : Contact) (a : R) {i j : Side} (hne : i ≠ j) :
    (lab k (1:R) i + lab k (1:R) j - a) - linearChange k (four k 1-a) i j =
      lost k (four k 1-a) - 2*same k 1 := by
  rw [proxy k a hne]
  unfold linearChange lost
  split <;> grind

def own (w : Cell → R) (b : Cell) (es : List Cell) : R :=
  total (fun e => same (contact b e) (w e)) es

theorem ownWeight (w : Cell → R) (b : Cell) (es : List Cell) (nd : es.Nodup) :
    own w b es = if b ∈ es then w b else 0 := by
  unfold own
  induction es with
  | nil => simp [total]
  | cons e xs ih =>
    obtain ⟨de, dx⟩ := List.nodup_cons.mp nd
    rw [total, ih dx]
    by_cases h : b = e
    · subst e; simp [same, contact, de]; grind
    · have hnot : contact b e ≠ .self := by
        unfold contact; split <;> grind
      simp [same, hnot, h]; grind

def load (w : Cell → R) (b : Cell) (i : Side) (es : List Cell) : R :=
  total (fun e => lab (contact b e) (w e) i) es

def U (w : Cell → R) (b : Cell) (es : List Cell) : R :=
  total (fun e => four (contact b e) (w e)) es

theorem fourLoads (w : Cell → R) (b : Cell) (es : List Cell) :
    U w b es = load w b row es + load w b col es + load w b diff es + load w b add es := by
  unfold U load
  induction es with
  | nil => simp only [total]; grind
  | cons e xs ih =>
    simp only [total, ih]
    unfold four
    grind

theorem massRemoved (w : Cell → R) (b : Cell) (es : List Cell)
    (nd : es.Nodup) (hb : b ∈ es) :
    total (fun e => lost (contact b e) (w e)) es = U w b es - 3*w b := by
  have aux (xs : List Cell) :
      total (fun e => lost (contact b e) (w e)) xs = U w b xs - 3*own w b xs := by
    unfold U own
    induction xs with
    | nil => simp only [total]; grind
    | cons e ys ih =>
      simp only [total, ih]
      rw [preciseLoss]; grind
  rw [aux, ownWeight w b es nd, ite_eq_left hb]

theorem pairMass (w : Cell → R) (b : Cell) (es : List Cell)
    (nd : es.Nodup) (hb : b ∈ es) {i j : Side} (hne : i ≠ j) :
    total (fun e => keepPairLoss (contact b e) (w e) i j) es =
      U w b es - load w b i es - load w b j es - 2*w b := by
  have aux (xs : List Cell) :
      total (fun e => keepPairLoss (contact b e) (w e) i j) xs =
        U w b xs - load w b i xs - load w b j xs - 2*own w b xs := by
    unfold U own load
    induction xs with
    | nil => simp only [total]; grind
    | cons e ys ih =>
      simp only [total, ih]
      rw [precisePair _ _ hne]; grind
  rw [aux, ownWeight w b es nd, ite_eq_left hb]

theorem squareCell (w : Cell → R) (b : Cell) (es : List Cell)
    (nd : es.Nodup) (hb : b ∈ es) :
    total (fun e => w e * lostNorm (contact b e) (w b)) es =
      6 * w b * w b * (U w b es - 4*w b) := by
  have aux (xs : List Cell) :
      total (fun e => w e * lostNorm (contact b e) (w b)) xs =
        6 * w b * w b * (U w b xs - 4*own w b xs) := by
    unfold U own
    induction xs with
    | nil => simp only [total]; grind
    | cons e ys ih =>
      simp only [total, ih]
      rw [preciseSquare]; grind
  rw [aux, ownWeight w b es nd, ite_eq_left hb]

theorem reciprocal (b e : Cell) : contact b e = contact e b := by
  simp only [contact, eq_comm (a := b) (b := e), eq_comm (a := coord b row) (b := coord e row),
    eq_comm (a := coord b col) (b := coord e col), eq_comm (a := coord b diff) (b := coord e diff),
    eq_comm (a := coord b add) (b := coord e add)]

def sq (w : Cell → R) (b : Cell) : R := w b * w b

/-- Only lost cells, only surviving ordered pairs, with zero padding.
    The separate surviving-weight perturbation is not counted here. -/
def lossTrace (w : Cell → R) (es : List Cell) (e : Cell) : R :=
  total (fun b => lostNorm (contact b e) (w b)) es

theorem normPoint (k : Contact) (p : R) :
    lostNorm k p = 6 * (four k (p*p) - 4*same k (p*p)) := by
  have hh := preciseSquare k 1 p
  cases k with
  | one t => cases t <;> simp [same, four, lab, hit] at * <;> grind
  | _ => simp [same, four, lab, hit] at * <;> grind

/-- For a fixed pivot e, exactly six times the sum over its four labels
    of the incident squared weights after excluding the pivot. -/
theorem squareAt (w : Cell → R) (e : Cell) (es : List Cell)
    (nd : es.Nodup) (he : e ∈ es) :
    lossTrace w es e = 6 * (U (sq w) e es - 4 * sq w e) := by
  have aux (xs : List Cell) :
      lossTrace w xs e = 6 * (U (sq w) e xs - 4 * own (sq w) e xs) := by
    unfold lossTrace U own sq
    induction xs with
    | nil => simp only [total]; grind
    | cons b ys ih =>
      simp only [total, ih]
      rw [normPoint (contact b e) (w b), reciprocal b e]
      grind
  rw [aux, ownWeight (sq w) e es nd, ite_eq_left he]

theorem pullCell (w : Cell → R) (b : Cell) (bs es : List Cell) :
    total (fun e => w e * lossTrace w (b::bs) e) es =
      total (fun e => w e * lostNorm (contact b e) (w b)) es +
      total (fun e => w e * lossTrace w bs e) es := by
  unfold lossTrace
  induction es with
  | nil => simp only [total]; grind
  | cons e xs ih =>
    simp only [total] at ih ⊢
    grind

/-- Exact weighted sum of the loss contribution, before division by
    total mass. This is 6Z minus 24 times the cubic mass. -/
theorem squareAverage (w : Cell → R) (es : List Cell) (nd : es.Nodup) :
    total (fun e => w e * lossTrace w es e) es =
      6 * total (fun b => sq w b * U w b es) es -
      24 * total (fun b => sq w b * w b) es := by
  have aux (bs : List Cell) (h : ∀ b ∈ bs, b ∈ es) :
      total (fun e => w e * lossTrace w bs e) es =
        6 * total (fun b => sq w b * U w b es) bs -
        24 * total (fun b => sq w b * w b) bs := by
    induction bs with
    | nil =>
      have hz (xs : List Cell) : total (fun e => w e * lossTrace w [] e) xs = 0 := by
        unfold lossTrace
        induction xs with
        | nil => rfl
        | cons e xs ih =>
          simp only [total] at ih ⊢
          grind
      rw [hz]; simp only [total]; grind
    | cons b xs ih =>
      have hb := h b (by simp)
      rw [pullCell, squareCell w b es nd hb, ih (fun c hc => h c (by simp [hc]))]
      simp only [total, sq]
      grind
  exact aux es (fun _ h => h)
end Deletion
