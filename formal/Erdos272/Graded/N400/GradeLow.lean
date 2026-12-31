module

public import Erdos272.Graded.N400.GradeDensePrefix
public import Erdos272.Graded.N400.GradeSweep
import all Erdos272.Graded.N400.GradeWeight

@[expose] public section
namespace JSP233.GradeLow
open StarCompletion GradeWindow GradeMass GradeBlock GradeCharge
open FirstSparseCut20258 PrivatePairExistence SourceBridge208 Density41 SparseSmall39
open PrefixCharge (rate safe)
open OffsetLine (budget)
open GapCorePoint (short cells)
open RowWindow (Row)
open CenterFill (fits)
open JointWindow (chargeAt)
open GradeFork (peak beneath)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

variable {N m v r j h ρ u : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T P : Finset ℤ}
variable {ys : List ℕ}

/-- The first prefix over N, starting at r, with the cut itself as
a sentinel. At the first possible index there is no earlier test. -/
def ceiling (n m v : ℕ) :=
  (2*((v-1)*(m-1)+2)*(n+41)+636*v-loss (v-3)-2*(v-2)*(m-v)*(n+41))/2

def Frame (n m r v : ℕ) (F : Finset (Finset ℤ)) :=
  (v≠r → (before F v).card≤n) ∧ (v<m → mass F≤ceiling n m v)

theorem first (hi : N≤696) (law : Legal (Ground N) F) (cut : Cut N F m c T)
    (pos : 4≤r) (rm : r≤m) : ∃ v,r≤v ∧ v≤m ∧ Frame N m r v F := by
  have ex : ∃ v,r≤v ∧ (m≤v ∨ N<(before F (v+1)).card) := ⟨m,rm,.inl le_rfl⟩
  let v := Nat.find ex
  have rv : r≤v := (Nat.find_spec ex).1
  refine ⟨v,rv,Nat.find_min' ex ⟨rm,.inl le_rfl⟩,?_,?_⟩
  · intro ne
    by_contra! many
    apply Nat.find_min ex (show v-1<v by omega)
    exact ⟨by omega,.inr (by rw [Nat.sub_add_cancel (by omega : 1≤v)]; exact many)⟩
  intro vm
  have z := dense_prefix (by omega) law cut v (by omega) vm
    ((Nat.find_spec ex).2.resolve_left (not_le.mpr vm))
  unfold ceiling
  omega

/-- Combine a shortest length in [a,b] with the observed prefix index.
The weight at a pays for every short member at index r. -/
def spend (n m r h w a b : ℕ) (ys : List ℕ) (v : ℕ) :=
  let y := chargeAt ys m 3 h a
  let x := min y (chargeAt ys m 3 h v)
  let z := PrefixCost.ordinary n m b
  let d := GradeSweep.D n m
  w*(if v<m then min z (ceiling n m v) else z)+x*d+(y-x)*(if v=r then d else n)

def check (n m r j u h p f w : ℕ) (ys : List ℕ) (cap : ℕ) : ℕ → List ℕ → Bool
  | a, [] => decide (cap<a)
  | a, b::bs => decide (a≤b ∧ b≤m ∧ fits n n (a-1) h p
      (f+peak j (u+1) (spend n m r h w a b ys))) && check n m r j u h p f w ys cap (b+1) bs

def probe (m r j u k h ρ cap : ℕ) (rs ts : List Row) (ys bs : List ℕ) (n : ℕ) :=
  let p := min (h-(n+1)/2) ((coeff rs n m+coeff ts n k)/100)
  let f := marked rs n m+marked ts n k+budget n m*ρ
  check n m r j u h p f (rate rs+rate ts) ys cap 4 bs

def Stop (low m r j u cap : ℕ) : Prop :=
  ∀ {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T P : Finset ℤ} {v : ℕ},
    low≤N → N≤696 → Legal (Ground N) F → B N<F.card → Cut N F m c T →
    P∈F → 4≤P.card → P.card≤cap → (∀ S∈F,P.card≤S.card) →
    j≤v → v≤u → v≤m → Frame N m r v F → False

theorem stop {low k cap : ℕ} (rs ts : List Row) (ys bs ns : List ℕ)
    (bounds : 400≤low ∧ 9≤k ∧ k≤m ∧ 348≤h)
    (tall : h≤UniformNumeric84364.value 226) (ok : (rs++ts).all safe=true)
    (localTest : short rs ts k m h 3 ys=true)
    (checks : cells (rs++ts) m h ρ 2 ns=true)
    (tab : (List.range' low (697-low)).all (probe m r j u k h ρ cap rs ts ys bs)=true) :
    Stop low m r j u cap := by
  intro N F c T P v lo hi law bad cut hp pt top least jv vu vm frame
  obtain ⟨start,small,km,ht⟩ := bounds
  have row := List.all_eq_true.mp tab N (List.mem_range'_1.mpr ⟨lo,by omega⟩)
  let p := min (h-(N+1)/2) ((coeff rs N m+coeff ts N k)/100)
  let f := marked rs N m+marked ts N k+budget N m*ρ
  let w := rate rs+rate ts
  have select {a} (bs : List ℕ) (ap : a≤P.card)
      (test : check N m r j u h p f w ys cap a bs=true) :
      ∃ i b,a≤ i ∧ i≤P.card ∧ P.card≤b ∧ b≤m ∧
        fits N N (i-1) h p (f+peak j (u+1) (spend N m r h w i b ys)) := by
    induction bs generalizing a with
    | nil => simp [check] at test; omega
    | cons b bs ih =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at test
      by_cases sm : P.card≤b
      · exact ⟨a,b,le_rfl,ap,sm,test.1.2.1,test.1.2.2⟩
      obtain ⟨i,d,e,z⟩ := ih (by omega) test.2
      exact ⟨i,d,by omega,z⟩
  obtain ⟨i,b,first',ip,pb,bm,paid⟩ := select bs pt row
  have need := force (v:=v) (by omega : 400≤N) (by omega) law bad ⟨small,km⟩ (by omega) tall
    ok checks localTest (by omega : 2≤ i) (fun S hs => ip.trans (least S hs)) paid
  apply need.not_ge
  refine le_trans ?_ (beneath _ jv (Nat.lt_succ_of_le vu))
  have z : mass F≤PrefixCost.ordinary N m b :=
    PrefixCost.simple law cut (by omega) hp (by omega) pb bm (Finset.Subset.refl _)
  have d : (before F m).card≤GradeSweep.D N m := by
    have := cut.sparse
    have e := degreeBudget_closed N m (by omega) (by omega)
    rw [Nat.choose_two_right] at e
    exact (GradeWeight.rooted law cut (Finset.Subset.refl _)).trans (by unfold GradeSweep.D; omega)
  unfold spend
  dsimp only
  apply Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ ?_) (Nat.mul_le_mul_left _ d))
    (Nat.mul_le_mul_left _ ?_)
  · split
    · exact le_min z (frame.2 ‹_›)
    exact z
  split
  · apply le_trans _ d
    apply Finset.card_le_card
    intro S hs
    obtain ⟨i,q⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨i,q.trans_le vm⟩
  exact frame.1 ‹_›

end JSP233.GradeLow
