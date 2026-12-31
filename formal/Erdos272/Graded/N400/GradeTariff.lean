module

public import Erdos272.Graded.N400.GradeBlockLines

@[expose] public section
namespace JSP233.GradeBlock
open GradePivot SparseSmall39
open StarCompletion GradeWindow GradeMass GapCorePoint
open GradeCharge (marked coeff)
open PrefixCharge (safe rate)
open OffsetLine (budget)
open JointWindow (chargeAt)
open CenterFill (fits)
open RowWindow (Row)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 32000

/-- Triples bound total defect, the prefix below l and the prefix below m.
The last two schedules use l=m+1. -/
def crowded (m n : ℕ) : List Caps :=
  [⟨(dense m).atN n,DegreeBudget n m,DegreeBudget n m⟩,
   ⟨(middle m).atN n,5*n,5*n⟩]

def sparse (m n : ℕ) : List Caps :=
  [⟨(light m).atN n,n,n⟩,⟨(rigid m).atN n,m,m⟩]

def room (m n : ℕ) := m*(m*(n/(m-2)))+5*n
def penult (m n : ℕ) : List Caps :=
  [⟨PrefixCost.ordinary n m (m-1),m+room m n,m⟩]
def finalLayer (m n : ℕ) : List Caps :=
  [⟨(layer m).atN n,room m n,0⟩,⟨PrefixCost.ordinary n m m,n,0⟩]

def test (m t l j h ρ : ℕ) (L : ℕ → List Caps) (rs ts : List Row) (ys : List ℕ) (n : ℕ) :=
  let p := min (h-(n+1)/2) ((coeff rs n l+coeff ts n j)/100)
  let f := marked rs n l+marked ts n j+budget n l*ρ
  let Y := chargeAt ys l (t-1) h t
  let X := min Y (chargeAt ys l (t-1) h m)
  let cost := (L n).map (payment (rate rs+rate ts) X Y)
  decide (fits n n (t-1) h p (f+cost.foldr max 0))

def Pass (m t l high : ℕ) (L : ℕ → List Caps) : Prop :=
  ∀ {N : ℕ} {F : Finset (Finset ℤ)}, 647≤N → N≤high → Legal (Ground N) F → B N<F.card →
    (∀ S∈F,t≤S.card) → ∀ b∈L N,b.holds F l m → False

theorem check {m t l high h ρ : ℕ} {L : ℕ → List Caps} (rs ts : List Row) (bs : List ℕ)
    (j : ℕ) (ys : List ℕ)
    (len : 2≤t) (low : 9≤j ∧ j≤l) (top : high≤696) (height : (high+1)/2≤h)
    (tall : h≤UniformNumeric84364.value 226) (ok : (rs++ts).all safe=true)
    (checks : cells (rs++ts) l h ρ 2 bs=true) (localTest : short rs ts j l h (t-1) ys=true)
    (globalTest : (List.range' 647 (high-646)).all (test m t l j h ρ L rs ts ys)=true) :
    Pass m t l high L := by
  intro N F lo hi law bad least b hb caps
  have tab := List.all_eq_true.mp globalTest N (List.mem_range'_1.mpr ⟨lo,by omega⟩)
  have paid := of_decide_eq_true tab
  have need := force (v:=m) (by omega : 400≤N) (by omega) law bad low
    (by omega) tall ok checks localTest len least paid
  have dom (x : ℕ) (L : List ℕ) (mem : x∈L) : x≤L.foldr max 0 := by
    induction L with
    | nil => simp at mem
    | cons a L ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp mem with e|mem
      · exact e.le.trans (le_max_left ..)
      exact (ih mem).trans (le_max_right ..)
  apply not_le_of_gt need
  refine le_trans ?_ (dom _ _ (List.mem_map.mpr ⟨b,hb,rfl⟩))
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ caps.1)
    (Nat.mul_le_mul_left _ caps.2.1)) (Nat.mul_le_mul_left _ caps.2.2)

end JSP233.GradeBlock
