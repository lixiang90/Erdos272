module

public import Erdos272.Graded.N400.GradeShared
public import Erdos272.Graded.N400.GradeWeight
public import Erdos272.Graded.N400.GradeBands
import all Erdos272.Graded.N400.GradeWeight

@[expose] public section
namespace JSP233.GradeWindow
open PrivatePairExistence
open scoped Classical

noncomputable def before (F : Finset (Finset ℤ)) (r : ℕ) :=
  (CrookedMembers F).filter fun S => S.card<r

end JSP233.GradeWindow

namespace JSP233.GradeMass
open StarCompletion FirstSparseCut20258 GradeWindow PrivatePairExistence SourceBridge208
open APClasses88404 Density41 IntrinsicTriples208 SparseSmall39
open GradeCharge (marked coeff scaled)
open PrefixCharge (safe valid rate Five)
open GapCorePoint (short local_bound cells splitCells)
open OffsetLine (special budget population)
open JointWindow (chargeAt)
open RowWindow (Row)
open CenterFill (fits upper)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

noncomputable def mass (F : Finset (Finset ℤ)) := ∑ S∈F, min 5 (Defect S)

/-- Keep the observed short population and the total truncated defect
as variables. No bound on either number is needed to apply this test. -/
theorem force {N t m h j K ρ D v : ℕ} {ys bs : List ℕ} {rs ts : List Row}
    {F : Finset (Finset ℤ)} (lo : 400≤N) (hi : N≤698) (law : Legal (Ground N) F)
    (bad : B N<F.card) (low : 9≤j ∧ j≤m) (height : (N+1)/2≤h)
    (tall : h≤UniformNumeric84364.value 226) (ok : (rs++ts).all safe=true)
    (checks : cells (rs++ts) m h ρ 2 bs=true) (localTest : short rs ts j m h K ys=true)
    (len : 2≤t) (least : ∀ S∈F, t≤S.card)
    (paid : fits N N (t-1) h (min (h-(N+1)/2) ((coeff rs N m+coeff ts N j)/100))
      (marked rs N m+marked ts N j+budget N m*ρ+D)) :
    let Y := chargeAt ys m K h t
    let X := min Y (chargeAt ys m K h v)
    D<(rate rs+rate ts)*mass F+X*(before F m).card+(Y-X)*(before F v).card := by
  dsimp only
  by_contra! lack
  apply not_le_of_gt bad
  apply upper le_rfl le_rfl (by omega : 62≤N) law paid
    (fun {S} hs _ => by have := least S hs; omega) (by omega)
  intro A sub
  let C := A.filter fun S => S.card≤225
  let Y := chargeAt ys m K h t
  let X := min Y (chargeAt ys m K h v)
  have inc : A⊆F := sub.trans (Finset.filter_subset _ _)
  have caps : Five F (mass F) := fun _ h => Finset.sum_le_sum_of_subset h
  have saved := ok
  simp only [List.all_append,Bool.and_eq_true] at saved
  have top (S) (hs : S∈C) := (Finset.mem_filter.mp hs).2
  have i : C⊆F := (Finset.filter_subset _ _).trans inc
  have x := scaled law le_rfl (low.1.trans low.2) i caps top saved.1
  have y := scaled law le_rfl low.1 i caps top saved.2
  have each (S) (hs : S∈A) : h≤(Pool S).card+(if special m S then ρ else 0)+
      (if S.card≤225 then PrimitiveWindow.pay rs m (MaxAPSize S) (Defect S)+
        PrimitiveWindow.pay ts j (MaxAPSize S) (Defect S) else 0)+(if S.card<m then X else 0)+
        (if S.card<v then Y-X else 0) := by
    have out := (Finset.mem_filter.mp (sub hs)).2
    by_cases small : S.card≤225
    · rw [ite_eq_left small]
      have localPay {r} (ge : r≤S.card) := local_bound (by omega : N≤2^18) (law.1 S (inc hs)) ge
        (valid ok) low.2 (by omega) (len.trans (least S (inc hs))) small out checks localTest
      have base := localPay (least S (inc hs))
      change h≤_+(if S.card<m then Y else 0) at base
      unfold X
      by_cases early : S.card<v
      · split_ifs at base ⊢ <;> omega
      have later := localPay (le_of_not_gt early)
      split_ifs at base later ⊢ <;> omega
    exact (UniformCardPool20258.pool_floor (by omega : N≤2^18) (law.1 S (inc hs))
      out (by decide : 4≤226) (by decide) (by omega) tall).trans (by omega)
  let R := A.filter fun S => special m S
  have r : R⊆F := (Finset.filter_subset _ _).trans inc
  have leg : Legal (Ground N) R := ⟨fun S hs => law.1 S (r hs),
    fun S hs U hu => law.2 S (r hs) U (r hu)⟩
  have rare := Nat.mul_le_mul_right ρ (population (l:=m) leg (by omega)
    (fun _ a => (Finset.mem_filter.mp a).2))
  have fewer := Nat.mul_le_mul_left (Y-X) (Finset.card_le_card (Finset.filter_subset_filter
    (fun S => S.card<v) sub))
  have size := Nat.mul_le_mul_left X (Finset.card_le_card (Finset.filter_subset_filter
    (fun S => S.card<m) sub))
  have sum := Finset.sum_le_sum each
  rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm A.card,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_filter,←Finset.sum_filter,←Finset.sum_filter,
    ←Finset.sum_filter,Finset.sum_const,smul_eq_mul,Finset.sum_const,smul_eq_mul,Finset.sum_const,smul_eq_mul,
    Finset.sum_add_distrib,Nat.mul_comm _ X,Nat.mul_comm _ (Y-X)] at sum
  have p := Nat.mul_le_mul_right (StepAP F 1).card
    (min_le_right (h-(N+1)/2) ((coeff rs N m+coeff ts N j)/100))
  have q := Nat.mul_le_mul_right (StepAP F 1).card (Nat.div_mul_le_self (coeff rs N m+coeff ts N j) 100)
  rw [Nat.mul_comm _ 100,Nat.mul_assoc,Nat.add_mul (coeff rs N m)] at q
  dsimp only [C] at x y
  dsimp only [R] at rare
  unfold before at lack
  change (rate rs+rate ts)*mass F+X*_+(Y-X)*_≤D at lack
  rw [Nat.add_mul,Nat.mul_comm (rate rs),Nat.mul_comm (rate ts)] at lack
  unfold marked
  omega

end JSP233.GradeMass
