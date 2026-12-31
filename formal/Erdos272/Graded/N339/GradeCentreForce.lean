module

public import Erdos272.Graded.N339.GradeCornerNet
import all Erdos272.Graded.N339.GradeGapsBands
public import Erdos272.Graded.N400.GradeSaving
import all Erdos272.Graded.N400.GradeSaving

@[expose] public section
namespace JSP233.GradeCentre
open StarCompletion FirstSparseCut20258 GradeWindow PrivatePairExistence SourceBridge208
open APClasses88404 Density41 IntrinsicTriples208 SparseSmall39
open GradeCharge (multiplier fixed)
open PrefixCharge (safe valid rate Five unit)
open GradeOmit (Counter fitsAll offset scaled bill coeff)
open JointWindow (chargeAt)
open RowWindow (Row)
open PrimitiveWindow (pay earned)
open GradeMass (mass)
open GradeBlank (owed)
open GradeGaps (Rates bands widths fee sheet local_bound cells short bonus)
open GradeOmit (BandPrice Dense ready)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 32000

variable {E L N t m h j K : ℕ} {ρ : Rates} {D v u : ℕ} {ys bs : List ℕ} {rs ts : List Row}
  {F A : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}

def Holds (F : Finset (Finset ℤ)) (n m j : ℕ) (b : BandPrice) :=
  (b.w≠0 → Dense n b.w (StepAP F 1).card ∧ ready n b.w m ∧ ready n b.w j) ∧
    (StepAP F 1).card≤b.u

theorem pick (law : Legal (Ground N) F) (pos : 1≤N) (m j : ℕ) :
    ∃ b∈bands N 0 (widths N m j), Holds F N m j b :=
  GradeGaps.chooseBand _ _ _ _ (GradeGaps.upper law pos)

def quote (b : BandPrice) (E : ℕ) (rs ts : List Row) (n u m j h : ℕ) (ρ : Rates) :=
  let q := sheet b rs ts n u m j h
  (q.1,q.2+fee n E ρ)

theorem force {b : BandPrice} (lo : 290≤N) (hi : N≤698) (law : Legal (Ground N) F)
    (counter : Counter L N F) (cut : Cut N F u c T)
    (low : 7≤j ∧ j≤m) (height : (N+1)/2≤h)
    (tall : h≤UniformNumeric84364.value 226) (ok : (rs++ts).all safe=true)
    (checks : cells E (rs++ts) m h ρ 2 bs=true) (localTest : short E ρ rs ts j m h K ys=true)
    (len : 2≤t) (leastF : ∀ S∈F,t≤S.card)
    (band : Holds F N m j b)
    (paid : fitsAll L [quote b E rs ts N u m j h ρ] N (t-1) h D=true) :
    let Y := chargeAt ys m K h t
    let X := min Y (chargeAt ys m K h v)
    D<owed F N t h (rate rs+rate ts)+X*(before F m).card+(Y-X)*(before F v).card := by
  dsimp only
  by_contra! lack
  let G := F.filter fun S => ¬S.card<t
  have part : G⊆F := Finset.filter_subset _ _
  have legal : Legal (Ground N) G :=
    ⟨fun S h => law.1 S (part h),fun S h U u => law.2 S (part h) U (part u)⟩
  have long (S) (hs : S∈G) : t≤S.card := le_of_not_gt (Finset.mem_filter.mp hs).2
  have total : G.card=F.card := by
    rw [show G=F from Finset.filter_true_of_mem (fun S hs => (leastF S hs).not_gt)]
  obtain ⟨x,lx,le,top,actual,bad⟩ := counter
  apply (show B x<G.card+0 by omega).not_ge
  let edge := b.w
  let p := (sheet b rs ts N u m j h).1
  let f := (sheet b rs ts N u m j h).2
  have validFee : GradeOmit.fitsAt L N (t-1) h p (f+fee N E ρ+D) :=
    of_decide_eq_true (List.all_eq_true.mp paid _ List.mem_cons_self)
  have bound : p≤h-(N+1)/2 := min_le_left ..
  have cap := band.1
  have sz : (StepAP G 1).card≤(StepAP F 1).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ part)
  have q : 100*(p*(StepAP G 1).card)+100*(bill edge rs N u m+bill edge ts N u j)≤
      (coeff edge rs N m+coeff edge ts N j)*(StepAP F 1).card+100*f :=
    GradeGaps.settle_le b h (coeff edge rs N m+coeff edge ts N j) (bill edge rs N u m+bill edge ts N u j) sz (fun e => (cap e).1) band.2
  refine offset (h:=h) (d:=0) (f:=f+fee N E ρ+D) (p:=p) ⟨lx,le,top⟩ actual lo hi law part legal
    long len (by omega) (by rw [Nat.mul_zero,Nat.add_zero];exact validFee) ?_
  let A := CrookedMembers G
  have sub : A⊆CrookedMembers F := Finset.filter_subset_filter _ part
  let C := A.filter fun S => S.card≤225
  let Y := chargeAt ys m K h t
  let X := min Y (chargeAt ys m K h v)
  have inc : A⊆F := sub.trans (Finset.filter_subset _ _)
  have least (S) (hs : S∈A) := long S (Finset.mem_filter.mp hs).1
  have saved := ok
  simp only [List.all_append,Bool.and_eq_true] at saved
  have top (S) (hs : S∈C) := (Finset.mem_filter.mp hs).2
  have i : C⊆F := (Finset.filter_subset _ _).trans inc
  have base (S) (hs : S∈C) := len.trans (least S (Finset.mem_filter.mp hs).1)
  have x := scaled edge lo (fun e => ⟨(cap e).1,(cap e).2.1⟩) law cut (low.1.trans low.2) i base top saved.1
  have y := scaled edge lo (fun e => ⟨(cap e).1,(cap e).2.2⟩) law cut low.1 i base top saved.2
  have each (S) (hs : S∈A) : h≤(Pool S).card+bonus E ρ S+
      (if S.card≤225 then PrimitiveWindow.pay rs m (MaxAPSize S) (Defect S)+
        PrimitiveWindow.pay ts j (MaxAPSize S) (Defect S) else 0)+(if S.card<m then X else 0)+
        (if S.card<v then Y-X else 0) := by
    have out := (Finset.mem_filter.mp (sub hs)).2
    by_cases small : S.card≤225
    · rw [ite_eq_left small]
      have localPay {r} (ge : r≤S.card) := local_bound (by omega : N≤2^18) (law.1 S (inc hs)) ge
        (valid ok) low.2 (by omega) (len.trans (least S hs)) small out checks localTest
      have base := localPay (least S hs)
      change h≤_+(if S.card<m then Y else 0) at base
      unfold X
      by_cases early : S.card<v
      · split_ifs at base ⊢ <;> omega
      have later := localPay (le_of_not_gt early)
      split_ifs at base later ⊢ <;> omega
    exact (UniformCardPool20258.pool_floor (by omega : N≤2^18) (law.1 S (inc hs))
      out (by decide : 4≤226) (by decide) (by omega) tall).trans (by omega)
  have rare := GradeGaps.total (A:=A) (N:=N) ⟨fun S hs => law.1 S (inc hs),
    fun S hs U hu => law.2 S (inc hs) U (inc hu)⟩ E ρ
  have fewer := Nat.mul_le_mul_left (Y-X) (Finset.card_le_card (Finset.filter_subset_filter
    (fun S => S.card<v) sub))
  have size := Nat.mul_le_mul_left X (Finset.card_le_card (Finset.filter_subset_filter
    (fun S => S.card<m) sub))
  have sum := Finset.sum_le_sum each
  rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm A.card,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_filter,←Finset.sum_filter,←Finset.sum_filter,
    Finset.sum_const,smul_eq_mul,Finset.sum_const,smul_eq_mul,
    Finset.sum_add_distrib,Nat.mul_comm _ X,Nat.mul_comm _ (Y-X)] at sum
  rw [Nat.add_mul (coeff edge rs N m)] at q
  dsimp only [C] at x y
  unfold before at lack
  let refund := ∑ d∈Finset.Icc 1 (N-1), GradeBlank.saved G N (t-1) h d
  change ((rate rs+rate ts)*mass F-refund)+X*_+(Y-X)*_≤D at lack
  rw [Nat.add_mul,Nat.mul_comm (rate rs),Nat.mul_comm (rate ts)] at lack
  dsimp only [refund] at lack
  dsimp only [A,X,Y] at x y sum rare size fewer lack
  unfold bill at q
  omega

end JSP233.GradeCentre
