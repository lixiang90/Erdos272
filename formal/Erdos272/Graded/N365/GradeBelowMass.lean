module

public import Erdos272.Graded.N365.GradeBelowBranch
public import Erdos272.Graded.N400.GradeMass

@[expose] public section
namespace JSP233.GradeBelow
open StarCompletion FirstSparseCut20258 GradeWindow PrivatePairExistence SourceBridge208
open APClasses88404 Density41 IntrinsicTriples208 SparseSmall39
open GradeCharge (marked amount coeff scaled)
open PrefixCharge (safe valid rate Five)
open GapCorePoint (cells)
open OffsetLine (special population)
open RowWindow (Row)
open CenterFill (fits grid)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 32000

variable {N m l b h ρ : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ} {rs : List Row}

def credit (rs : List Row) (n l h : ℕ) := min (h-(n+1)/2) (coeff rs n l/100)

/-- Cost of the entire crooked family after paying h for each short member.
Only members of size at least l need a mark. -/
private theorem population_net {bs : List ℕ} {δ : ℕ} (hi : N≤399)
    (law : Legal (Ground N) F) (base : ∀ S∈CrookedMembers F,δ≤(Pool S).card)
    (low : 9≤l) (height : h≤UniformNumeric84364.value 226)
    (ok : rs.all safe=true ∧ rate rs=0) (checks : cells rs l h ρ 2 bs=true) :
    h*(CrookedMembers F).card+credit rs N l h*(StepAP F 1).card ≤
      GradeFresh.used (CrookedMembers F)+marked rs N l+OffsetLine.budget N l*ρ+
        (h-δ)*(before F l).card := by
  let A := CrookedMembers F
  let C := A.filter fun S => S.card≤225
  have inc : A⊆F := Finset.filter_subset _ _
  have caps : Five F (GradeMass.mass F) := fun _ sub => Finset.sum_le_sum_of_subset sub
  have i : C⊆F := (Finset.filter_subset _ _).trans inc
  have x := scaled law le_rfl low i caps (fun _ hs => (Finset.mem_filter.mp hs).2) ok.1
  rw [ok.2,Nat.mul_zero,Nat.mul_zero,Nat.add_zero] at x
  have each (S) (hs : S∈A) : h≤(Pool S).card+(if special l S then ρ else 0)+
      (if S.card≤225 then PrimitiveWindow.pay rs l (MaxAPSize S) (Defect S) else 0)+
      (if S.card<l then h-δ else 0) := by
    have out := (Finset.mem_filter.mp hs).2
    by_cases short : S.card<l
    · have := base S hs
      rw [ite_eq_left short]; omega
    have long : l≤S.card := le_of_not_gt short
    by_cases small : S.card≤225
    · have part : l≤MaxAPSize S+Defect S := by unfold Defect; omega
      rw [ite_eq_left small,PrimitiveWindow.same part,ite_eq_right short,Nat.add_zero]
      exact GapCorePoint.point (by omega : N≤2^18) (law.1 S (inc hs)) (valid ok.1)
        (by omega) long small out (two_le_maxAPSize (by omega)) checks
    exact (UniformCardPool20258.pool_floor (by omega : N≤2^18) (law.1 S (inc hs))
      out (by decide : 4≤226) (by decide) (by omega) height).trans (by omega)
  let R := A.filter fun S => special l S
  have r : R⊆F := (Finset.filter_subset _ _).trans inc
  have leg : Legal (Ground N) R := ⟨fun S hs => law.1 S (r hs),
    fun S hs U hu => law.2 S (r hs) U (r hu)⟩
  have rare := Nat.mul_le_mul_right ρ (population (l:=l) leg (by omega)
    (fun _ a => (Finset.mem_filter.mp a).2))
  have sum := Finset.sum_le_sum each
  rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm A.card,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_add_distrib,←Finset.sum_filter,←Finset.sum_filter,←Finset.sum_filter,
    Finset.sum_const,smul_eq_mul,Finset.sum_const,smul_eq_mul,Nat.mul_comm _ (h-δ)] at sum
  have q := Nat.mul_le_mul_right (StepAP F 1).card (Nat.div_mul_le_self (coeff rs N l) 100)
  rw [Nat.mul_comm _ 100,Nat.mul_assoc] at q
  have p := Nat.mul_le_mul_right (StepAP F 1).card
    (min_le_right (h-(N+1)/2) (coeff rs N l/100))
  dsimp only [C] at x
  dsimp only [R] at rare
  change h*A.card+_≤GradeFresh.used A+_+_+(h-δ)*(A.filter (fun S => S.card<l)).card
  unfold marked credit GradeFresh.used
  omega

private theorem population_cost {bs : List ℕ} (hi : N≤399)
    (law : Legal (Ground N) F) (low : 9≤l) (height : h≤UniformNumeric84364.value 226)
    (ok : rs.all safe=true ∧ rate rs=0) (checks : cells rs l h ρ 2 bs=true) :
    h*(CrookedMembers F).card+credit rs N l h*(StepAP F 1).card ≤
      GradeFresh.used (CrookedMembers F)+marked rs N l+OffsetLine.budget N l*ρ+
        h*(before F l).card := by
  exact population_net (δ:=0) hi law (fun _ _ => Nat.zero_le _) low height ok checks

def test (rs : List Row) (l b h ρ d n : ℕ) :=
  decide (d≤GradeFresh.initial n ∧ fits n n d h (credit rs n l h)
    (marked rs n l+OffsetLine.budget n l*ρ+(h-1)*DegreeBudget n b+
      h*(b*(∑ i∈Finset.range (d+1),i.choose 2))))

/-- The two roots need not agree. The common point of all members of size
at most d saves on APs. The earlier cut root bounds the short non-APs. -/
theorem exclude {d : ℕ} {bs : List ℕ} (lo : 290≤N) (hi : N≤399)
    (law : Legal (Ground N) F) (bad : B N<F.card) (cut : First N F m c T)
    (left : l≤m) (right : m≤b)
    (low : 9≤l) (rateH : (N+1)/2≤h) (height : h≤UniformNumeric84364.value 226)
    (ok : rs.all safe=true ∧ rate rs=0) (checks : cells rs l h ρ 2 bs=true)
    (check : test rs l b h ρ d N=true) : False := by
  obtain ⟨x,hx,short⟩ := GradeFresh.common (by omega) hi law bad
  obtain ⟨Q,hq,out,sm⟩ := cut.all_miss x hx
  have hp : credit rs N l h+(N+1)/2≤h := by unfold credit; omega
  unfold test at check
  obtain ⟨depth,fit⟩ := of_decide_eq_true check
  have bill := trim (d:=d) (by omega) law hp (fun S hs len => short S hs (len.trans depth))
    (Finset.mem_filter.mp hq).1 out
  have one (S) (hs : S∈CrookedMembers F) : 1≤(Pool S).card := by
    obtain ⟨mem,no⟩ := Finset.mem_filter.mp hs
    exact GradeAvoiders.one_triple (by omega : N≤2^18) (law.1 S mem) no
      (SmallKernel112.actual_member_nonempty_of_two law (by unfold B at bad; omega) mem)
  have rows := population_net hi law one low height ok checks
  have cover : before F l⊆RootPart (CrookedMembers F) c := by
    intro S hs
    obtain ⟨hf,lt⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨hf,Classical.byContradiction fun miss =>
      lt.not_ge (left.trans (cut.earlier S hf miss))⟩
  have cap := (Finset.card_le_card cover).trans
    (MixedOmitter20258.actual_degree law (Finset.mem_filter.mp cut.omitter).1 cut.misses)
  rw [cut.size] at cap
  have funds := Nat.mul_le_mul_left (h-1) (cap.trans (degreeBudget_mono N right))
  have shortFee := Nat.mul_le_mul_left h
    (Nat.mul_le_mul_right (∑ i∈Finset.range (d+1),i.choose 2) (sm.trans right))
  unfold fits at fit
  rw [B,Nat.choose_two_right] at bad
  have force := Nat.mul_lt_mul_of_pos_left bad (by omega : 0<h)
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_one] at bill fit force
  omega

def Reject (a l : ℕ) (limit : ℕ → ℕ) : Prop :=
  ∀ {N m : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ},
    a≤N → N≤399 → Legal (Ground N) F → B N<F.card → First N F m c T →
      l≤m → m≤limit N → False

theorem reject {a d : ℕ} {limit : ℕ → ℕ} (rows : List Row) (bs : List ℕ)
    (range : 290≤a ∧ 9≤l ∧ 200≤h) (height : h≤UniformNumeric84364.value 226)
    (ok : rows.all safe=true ∧ rate rows=0) (checks : cells rows l h ρ 2 bs=true)
    (run : (List.range' a (400-a)).all (fun n => test rows l (limit n) h ρ d n)=true) :
    Reject a l limit := by
  intro N m F c T lo hi law bad cut left right
  exact exclude (d:=d) (by omega) hi law bad cut left right range.2.1 (by omega) height ok checks
    (List.all_eq_true.mp run N (List.mem_range'_1.mpr ⟨lo,by omega⟩))

end JSP233.GradeBelow
