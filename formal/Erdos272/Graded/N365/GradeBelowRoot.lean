module

public import Erdos272.Graded.N365.GradeBelowMass
import all Erdos272.Graded.N365.GradeBelowMass
import all Erdos272.Graded.N400.GradeSeed

@[expose] public section
namespace JSP233.GradeBelow
open StarCompletion PrivatePairExistence SparseSmall39 IntrinsicTriples208
open GradeWindow APClasses88404 AnchorCompletion38
open GradeCharge (marked coeff)
open PrefixCharge (safe rate)
open RowWindow (Row)
open CenterFill (grid)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 32000

noncomputable def omitted (F : Finset (Finset ℤ)) (c : ℤ) :=
  (CrookedMembers F).filter fun S => c∉S

def factor (n : ℕ) := if n<294 then 20 else if n<310 then 15 else if n<339 then 13
  else if n<354 then 10 else if n<370 then 9 else if n<380 then 8 else 7

def cap (n : ℕ) := factor n*n

variable {N l h u : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ} {rs : List Row}

def Fits (n l h u : ℕ) (rs : List Row) : Prop :=
  (n+1)/2≤h ∧ h≤u ∧
    grid n 4 h (credit rs n l h)+6000000*(marked rs n l+h*(DegreeBudget n l+10*l)) ≤
      6000000*(h*(n*(n-1)/2+1+(n-1)/4)+(u-h)*cap n)

instance (n l h u : ℕ) (rs : List Row) : Decidable (Fits n l h u rs) := by
  unfold Fits
  infer_instance

/-- At the actual minimum l, charge the sets missing c at the higher
marked rate u, but buy the AP shadow at h. Each such set pays u-h. -/
theorem short_bound {bs : List ℕ} (lo : 290≤N) (hi : N≤399) (law : Legal (Ground N) F)
    (bad : B N<F.card) (small : ∀ S∈F,S.card≤4 → c∈S)
    (ht : T∈omitted F c) (size : T.card=l) (least : ∀ S∈omitted F c,l≤S.card)
    (low : 9≤l) (height : u≤UniformNumeric84364.value 226)
    (ok : rs.all safe=true ∧ rate rs=0) (checks : GapCorePoint.cells rs l u 0 2 bs=true)
    (fit : Fits N l h u rs) : (omitted F c).card<cap N := by
  by_contra! many
  obtain ⟨rateH,le,test⟩ := fit
  let H := CrookedMembers F
  let R := RootPart H c
  have part : R.card+(omitted F c).card=H.card := Finset.card_filter_add_card_filter_not _
  have inc : before F l⊆R := by
    intro S hs
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨a,Classical.byContradiction fun miss =>
      b.not_ge (least S (Finset.mem_filter.mpr ⟨a,miss⟩))⟩
  obtain ⟨a,out⟩ := Finset.mem_filter.mp ht
  have mem := (Finset.mem_filter.mp a).1
  have root : R.card≤DegreeBudget N l := size ▸ MixedOmitter20258.actual_degree law mem out
  have hp : credit rs N l h+(N+1)/2≤h := by unfold credit; omega
  have bill := trim (by omega) law hp small mem out
  rw [size,show (∑ i∈Finset.range (4+1),i.choose 2)=10 by decide,Nat.mul_comm l 10] at bill
  have pay := population_cost hi law low height ok checks
  have gain := Nat.mul_le_mul_right (StepAP F 1).card
    (show credit rs N l h≤credit rs N l u by unfold credit; omega)
  have count := Nat.mul_le_mul_left u (Finset.card_le_card inc)
  have limit := Nat.mul_le_mul_left h root
  have saving := Nat.mul_le_mul_left (u-h) many
  have eq : (u-h)*(omitted F c).card+h*(omitted F c).card=u*(omitted F c).card := by
    rw [←Nat.add_mul,Nat.sub_add_cancel le]
  rw [B,Nat.choose_two_right] at bad
  have force := Nat.mul_lt_mul_of_pos_left bad (by omega : 0<h)
  change R.card+(omitted F c).card=(CrookedMembers F).card at part
  rw [←part] at bill pay
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_one,Nat.mul_zero,Nat.add_zero] at bill pay test force
  omega

/-- Above 35, keep the full quadratic with the exceptional single
marks counted by GradeRare, at any lower bound for the minimum. -/
theorem long_bound {r : ℕ} (lo : 290≤N) (hi : N≤399) (hc : c∈Ground N)
    (law : Legal (Ground N) F) (bad : B N<F.card) (small : ∀ S∈F,S.card≤4 → c∈S)
    (ht : T∈omitted F c) (least : ∀ S∈omitted F c,T.card≤S.card) (floor : 36≤l) (size : l≤T.card)
    (fit : GradeSeed.valid N l h r) : (omitted F c).card<r := by
  by_contra! many
  let H := CrookedMembers F
  let E := omitted F c
  have subH : E⊆H := Finset.filter_subset _ _
  have sub : E⊆F := subH.trans (Finset.filter_subset _ _)
  have miss := (Finset.mem_filter.mp ht).2
  have proper : T ⊂ Ground N := Finset.ssubset_iff_subset_ne.mpr
    ⟨law.1 T (sub ht),fun he => miss (he ▸ hc)⟩
  have sz : T.card < N := by simpa only [ground_card] using Finset.card_lt_card proper
  have root := MixedOmitter20258.actual_quadratic (by omega : 2≤N) law (sub ht) miss sz
  unfold ShortTransversal20258.rootPrice at root
  have more : ((((RootPart H c).card+T.card*10:ℕ):ℝ))≤
      (T.card:ℝ)*(N+9)-((T.card:ℝ)^2+T.card)/2 := by
    push_cast
    unfold H
    linarith only [root]
  have paid := GradeSeed.mass (E:=E) (by omega : N≤698)
    ⟨fun S h => law.1 S (sub h),fun S h U u => law.2 S (sub h) U (sub u)⟩
    (fun S h => (Finset.mem_filter.mp (subH h)).2) floor size least
  have part : (RootPart H c).card+E.card=(CrookedMembers F).card :=
    Finset.card_filter_add_card_filter_not _
  have bill := trim (by omega) law (show 0+(N+1)/2≤h by simpa only [Nat.zero_add] using fit.1)
    small (sub ht) miss
  rw [Nat.mul_zero,Nat.zero_mul,Nat.add_zero,←part,
    show (∑ i∈Finset.range (4+1),i.choose 2)=10 by decide] at bill
  have tot := Finset.sum_le_sum_of_subset (f:=fun S => (Pool S).card) subH
  have due : 6000000*h*(N*(N-1)/2+1+(N-1)/4)+6000000*(∑ S∈E,(Pool S).card) ≤
      grid N 4 h 0+6000000*h*((RootPart H c).card+T.card*10+E.card) := by
    rw [B,Nat.choose_two_right] at bad
    unfold GradeFresh.used at bill
    unfold H at tot
    have lim := Nat.mul_le_mul_left (6000000*h) bad.le
    rw [add_right_comm _ (T.card*10)]
    rw [Nat.mul_add 6000000 (h*F.card),←Nat.mul_assoc] at bill
    omega
  exact GradeSeed.infeasible fit floor (s:=T.card) (C:=(((RootPart H c).card+T.card*10:ℕ):ℝ))
    (y:=E.card) (P:=((∑ S∈E,(Pool S).card:ℕ):ℝ)) (by exact_mod_cast size)
    (by exact_mod_cast many) more paid (by exact_mod_cast due)

def height (n l : ℕ) := (if l=25 then 85 else if n<339 then 90 else 95)*n/100

def Short (l : ℕ) : Prop :=
  ∀ {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ},
  290≤N → N≤399 → topSize N<l → Legal (Ground N) F → B N<F.card →
    (∀ S∈F,S.card≤4 → c∈S) → T∈omitted F c → T.card=l →
    (∀ S∈omitted F c,l≤S.card) → (omitted F c).card<cap N

def testRate (l u : ℕ) (rows : List Row) (n : ℕ) :=
  decide (topSize n<l → Fits n l (height n l) u rows)

theorem short_table (rows : List Row) (bs : List ℕ)
    (range : 9≤l ∧ u≤UniformNumeric84364.value 226)
    (ok : rows.all safe=true ∧ rate rows=0) (checks : GapCorePoint.cells rows l u 0 2 bs=true)
    (run : (List.range' 290 110).all (testRate l u rows)=true) : Short l := by
  intro N F c T lo hi low law bad small mem size least
  have t := List.all_eq_true.mp run N (List.mem_range'_1.mpr ⟨lo,by omega⟩)
  exact short_bound lo hi law bad small mem size least range.1 range.2 ok checks
    ((of_decide_eq_true t) low)

end JSP233.GradeBelow
