module

public import Erdos272.Graded.N400.GradeNarrow
import all Erdos272.Graded.N400.GradeWeight

@[expose] public section
namespace JSP233.GradeRange
open StarCompletion GradeWindow GradeMass GradeBlock GradeCharge
open FirstSparseCut20258 PrivatePairExistence Density41 SparseSmall39
open PrefixCharge (safe rate)
open GapCorePoint (cells short)
open RowWindow (Row)
open OffsetLine (budget)
open CenterFill (fits)
open JointWindow (chargeAt)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 32000

variable {N m l d h v r x y : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T P : Finset ℤ}

/-- Invert the class bound at an arbitrary prefix. -/
def ceilingZ (n m s : ℕ) :=
  (2*((s-1)*(m-1)+2)*(n+41)+636*s-loss (s-3))/2

theorem ceilingZ_le (limit : Restriction N m F) (pos : 1≤v) (vm : v≤m)
    (many : m<(before F v).card) : mass F≤ceilingZ N m (v-1) := by
  have e := limit (v-1) (by omega) (by
    rw [ite_eq_left (by omega : v-1<m),Nat.sub_add_cancel pos]
    exact many)
  unfold ceilingZ
  omega

/-- The two nested prefixes first exceed m at one of three stages.
We retain the short transversal bound in each stage. -/
def bill (n m v z w x y : ℕ) :=
  let D := DegreeBudget n m
  max (w*z+x*m+(y-x)*m) (max
    (w*min z (ceilingZ n m (m-1))+x*D+(y-x)*m)
    (w*min z (ceilingZ n m (v-1))+x*D+(y-x)*D))

theorem spend {w z : ℕ} (hi : N≤696) (law : Legal (Ground N) F)
    (cut : Cut N F m c T) (pos : 1≤v) (vm : v≤m) (cap : mass F≤z) :
    w*mass F+x*(before F m).card+(y-x)*(before F v).card≤bill N m v z w x y := by
  have limit := restriction (by omega) law cut (by omega)
  have short : (before F v).card≤(before F m).card := by
    apply Finset.card_le_card
    intro S hs
    obtain ⟨i,h⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨i,h.trans_le vm⟩
  have d : (before F m).card≤DegreeBudget N m := GradeWeight.rooted law cut (Finset.Subset.refl _)
  have bound {a b k : ℕ} (i : mass F≤a) (j : (before F m).card≤b) (p : (before F v).card≤k) :
      w*mass F+x*(before F m).card+(y-x)*(before F v).card≤w*a+x*b+(y-x)*k :=
    Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ i) (Nat.mul_le_mul_left _ j))
      (Nat.mul_le_mul_left _ p)
  by_cases low : (before F m).card≤m
  · exact le_max_of_le_left (bound cap low (short.trans low))
  apply le_max_of_le_right
  by_cases few : (before F v).card≤m
  · have u := ceilingZ_le limit (by omega) le_rfl (not_le.mp low)
    exact le_max_of_le_left (bound (le_min cap u) d few)
  have u := ceilingZ_le limit pos vm (not_le.mp few)
  exact le_max_of_le_right (bound (le_min cap u) d (short.trans d))

/-- A knot (a,b) covers shortest lengths from a through b. -/
def debit (n m v h w : ℕ) (ys : List ℕ) (a b : ℕ) :=
  let y := chargeAt ys m 2 h a
  bill n m v (PrefixCost.ordinary n m b) w (min y (chargeAt ys m 2 h v)) y

def stairs (n m v h p f w : ℕ) (ys : List ℕ) : ℕ → List ℕ → Bool
  | a, [] => decide (m<a)
  | a, b::bs => decide (a≤b ∧ b≤m ∧ fits n n (a-1) h p (f+debit n m v h w ys a b)) &&
    stairs n m v h p f w ys (b+1) bs

theorem select {a t p f w : ℕ} {ys bs : List ℕ} (at' : a≤t) (tm : t≤m)
    (ok : stairs N m v h p f w ys a bs=true) :
    ∃ i j,a≤ i ∧ i≤t ∧ t≤j ∧ j≤m ∧ fits N N (i-1) h p (f+debit N m v h w ys i j) := by
  induction bs generalizing a with
  | nil => simp [stairs] at ok; omega
  | cons b bs ih =>
    simp only [stairs,Bool.and_eq_true,decide_eq_true_eq] at ok
    by_cases small : t≤b
    · exact ⟨a,b,le_rfl,at',small,ok.1.2.1,ok.1.2.2⟩
    obtain ⟨i,j,e,q⟩ := ih (by omega) ok.2
    exact ⟨i,j,ok.1.1.trans ((Nat.le_succ b).trans e),q⟩

def probe (m v j h ρ a : ℕ) (rs ts : List Row) (ys stops : List ℕ) (n : ℕ) :=
  let p := min (h-(n+1)/2) ((coeff rs n m+coeff ts n j)/100)
  let f := marked rs n m+marked ts n j+budget n m*ρ
  stairs n m v h p f (rate rs+rate ts) ys a stops

def Stop (a b m t : ℕ) : Prop :=
  ∀ {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ},
    a≤N → N≤b → Legal (Ground N) F → B N<F.card → Cut N F m c T →
    (∀ S∈F,t≤S.card) → False

theorem stop {a b j ρ t : ℕ} (rs ts : List Row) (ys stops bs : List ℕ)
    (bounds : 400≤a ∧ b≤696 ∧ 2≤t ∧ 9≤j ∧ j≤m ∧ 1≤v ∧ v≤m ∧ (b+1)/2≤h)
    (height : h≤UniformNumeric84364.value 226) (ok : (rs++ts).all safe=true)
    (localTest : short rs ts j m h 2 ys=true)
    (checks : cells (rs++ts) m h ρ 2 bs=true)
    (tab : (List.range' a (b+1-a)).all (probe m v j h ρ t rs ts ys stops)=true) :
    Stop a b m t := by
  intro N F c T lo hi law bad cut len
  have row := List.all_eq_true.mp tab N (List.mem_range'_1.mpr ⟨lo,by omega⟩)
  obtain ⟨P,hp,pt,tm,least⟩ := GradeWeight.minimum law bad cut
  obtain ⟨i,k,ti,it,tk,km,paid⟩ := select (len P hp) tm row
  have pos : 2≤ i := by omega
  have need := force (v:=v) (by omega : 400≤N) (by omega) law bad ⟨by omega,by omega⟩
    (by omega) height ok checks localTest pos (fun V hv => it.trans (least V hv)) paid
  have cap : mass F≤PrefixCost.ordinary N m k :=
    PrefixCost.simple law cut (by omega) hp pt tk km (Finset.Subset.refl _)
  exact need.not_ge (spend (by omega) law cut (by omega : 1≤v) (by omega) cap)

end JSP233.GradeRange
