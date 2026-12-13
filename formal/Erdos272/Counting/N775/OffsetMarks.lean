module

public import Erdos272.Counting.N950.MarginMarks

@[expose] public section
namespace JSP233.OffsetWindow
open VisibleWindow (blend prior barrier scale fixedPart denied interpolate denial)
open StarCompletion APGeometry APCount41 SourceBridge208 FarCapacity112
open CoverWindow (zone zone_sub)
open scoped Classical BigOperators
set_option autoImplicit false
open DoubleWindow (Pivot single)
open StrideWindow ConcentratedPopulation20258
open TwinMarks (extra)


open MarginWindow (discount count loss pivot_bound exterior)

/-- Read the strides in decreasing order. Each prefix of d strides
may use at most r*d. At a stride, spend up to the rounding of the
rate at which the exterior estimate supersedes the uniform bound. -/
def bid (n a k d : ℕ) := (100*scale n a k d + d/2)/d

def ledger (n a k top r D : ℕ) : ℕ → ℕ × ℕ
  | 0 => (r*D,0)
  | j+1 =>
    let u := ledger n a k top r D j
    let d := D-j
    let v := min u.1 (bid n a k d)
    (min (r*(d-1)) (u.1-v),u.2+blend (prior n a k top d) (fixedPart n a k d)
      (scale n a k d) v d)

def total (n a k top r D : ℕ) := (ledger n a k top r D D).2

def offer (n a k top r D d : ℕ) :=
  min (ledger n a k top r D (D-d)).1 (bid n a k d)

def amount (n a k top r D d : ℕ) :=
  blend (prior n a k top d) (fixedPart n a k d) (scale n a k d) (offer n a k top r D d) d

theorem total_eq (n a k top r D : ℕ) :
    total n a k top r D=∑ d∈Finset.Icc 1 D,amount n a k top r D d := by
  suffices ∀ i≤D,(ledger n a k top r D (D-i)).2+(∑ d∈Finset.Icc 1 i,amount n a k top r D d)=
      total n a k top r D by
    simpa [ledger] using (this D le_rfl).symm
  intro i
  induction i with
  | zero => simp [total]
  | succ i ih =>
    intro le
    have eq := ih (by omega)
    rw [show D-i=D-(i+1)+1 by omega,ledger] at eq
    simp only [show D-(D-(i+1))=i+1 by omega] at eq
    rw [Finset.sum_Icc_succ_top (by omega),Nat.add_comm (∑ d∈_,_),←Nat.add_assoc]
    exact eq

/-- Summation by parts with the unused credit of each prefix. -/
private theorem transfer (n a k top r D : ℕ) (A : ℕ → ℕ) (mono : ∀ d,A (d+1)≤A d) :
    (∑ d∈Finset.Icc 1 D,offer n a k top r D d*A d) ≤ r*(∑ d∈Finset.Icc 1 D,A d) := by
  let c := fun i => (ledger n a k top r D (D-i)).1
  let left := fun i => r*i-c i
  have cap (i) (le : i≤D) : c i≤r*i := by
    dsimp [c]
    generalize h : D-i=j
    cases j with
    | zero =>
      rw [ledger,show D=i by omega]
    | succ j =>
      rw [ledger]
      simp only [show D-j-1=i by omega]
      exact min_le_left ..
  have step (i) (le : i+1≤D) : left (i+1)+offer n a k top r D (i+1)≤left i+r := by
    have p : c i+offer n a k top r D (i+1)≤c (i+1) := by
      unfold c offer
      rw [show D-i=D-(i+1)+1 by omega,ledger]
      simp only [show D-(D-(i+1))=i+1 by omega]
      omega
    have := cap (i+1) le
    unfold left
    rw [Nat.mul_succ] at *
    omega
  suffices ∀ i≤D,(∑ d∈Finset.Icc 1 i,offer n a k top r D d*A d)+left i*A i ≤
      r*(∑ d∈Finset.Icc 1 i,A d) by have := this D le_rfl; omega
  intro i
  induction i with
  | zero => simp [left]
  | succ i ih =>
    intro le
    have prev := ih (by omega)
    have cash := Nat.mul_le_mul_right (A (i+1)) (step i le)
    rw [Nat.add_mul,Nat.add_mul] at cash
    have := Nat.mul_le_mul_left (left i) (mono i)
    rw [Finset.sum_Icc_succ_top (by omega),Finset.sum_Icc_succ_top (by omega),Nat.mul_add]
    omega

noncomputable section
/-- Count all strides at once, using the two shorter ranges for each point. -/
theorem improved {n a k top : ℕ} {A : Finset (Finset ℤ)} {F : Finset (Finset ℤ)}
    (law : Legal (Ground n) F)
    (inF : A⊆F)
    (pos : 0<a) (large : ∀ S∈A,a+1≤MaxAPSize S) (size : ∀ S∈A,S.card≤top)
    (few : ∀ S∈A,Defect S≤k) (r : ℕ) :
    100*((∑ S∈A,Defect S)+(∑ x∈Ground n,discount n a k (zone F x).card))+
      r*(∑ x∈Ground n,denied n a k (zone F x).card)≤
      100*(n*((n-1)/a+second n a k))+total n a k top r ((n-1)/a)+r*(n*((n-1)/a)) := by
  classical
  have legal : Legal (Ground n) A := ⟨fun S hs => law.1 S (inF hs),fun S hs T ht => law.2 S (inF hs) T (inF ht)⟩
  obtain ⟨P,step,chosen⟩ := FarJoint112.exists_maximum_core_selection
    (F:=A) (fun S hs => Finset.card_pos.mp (by have := large S hs; have := maxAPSize_le_card S; omega))
  have card (S : Finset ℤ) (hs : S∈A) : (P S).card=MaxAPSize S := by
    have h := (chosen S hs).1
    exact le_antisymm (AP_card_le_max h.2.1 h.1) (Finset.sup_le (fun R hr =>
      h.2.2 R (Finset.mem_powerset.mp (Finset.mem_filter.mp hr).1) (Finset.mem_filter.mp hr).2))
  have remnant (S : Finset ℤ) (hs : S∈A) : (S\P S).card=Defect S := by
    rw [Finset.card_sdiff_of_subset (chosen S hs).1.1,card S hs]; rfl
  have len (S : Finset ℤ) (hs : S∈A) : a+1≤(P S).card := by
    rw [card S hs]
    exact large S hs
  let D := Finset.Icc 1 ((n-1)/a)
  have maps (S : Finset ℤ) (hs : S∈A) : step S∈D := by
    obtain ⟨p,ap⟩ := (chosen S hs).2
    have h := single (legal.1 S hs) (chosen S hs).1 (chosen S hs).2 (len S hs)
    have := ap.1
    exact Finset.mem_Icc.mpr ⟨by omega,(Nat.le_div_iff_mul_le pos).mpr (by omega)⟩
  let C := fun d => A.filter (fun S => step S=d)
  let fee := fun d => (∑ S∈C d,Defect S)+(if d≤second n a k then rebate n a k else 0)+extra n a k top d
  have block (d) (hd : d∈D) : fee d≤perStride n a k top d ∧
      ∃ t : ℤ,∃ H : Finset (Finset ℤ), Pivot (C d) H P d t ∧
        fee d+n*occupancy n a k d ≤ perStride n a k top d+(∑ S∈H,(S\P S).card) := by
    let G := C d
    have sub : G⊆A := Finset.filter_subset _ _
    have legalG : Legal (Ground n) G := ⟨fun S hs => legal.1 S (sub hs),fun S hs T ht => legal.2 S (sub hs) T (sub ht)⟩
    unfold fee
    have eq : (∑ S∈C d,Defect S)=∑ S∈G,(S\P S).card := Finset.sum_congr rfl (fun S hs => (remnant S (sub hs)).symm)
    rw [eq]
    have fits := (Nat.le_div_iff_mul_le pos).mp (Finset.mem_Icc.mp hd).2
    have npos : 0<n := by
      have h := Nat.mul_pos (Finset.mem_Icc.mp hd).1 pos
      omega
    by_cases early : d≤second n a k
    · simp only [extra,ite_eq_left early]
      simpa only [ite_eq_left early] using TwinStride.stride legalG (Finset.mem_Icc.mp hd).1 (by omega) pos (fun S hs => (chosen S (sub hs)).1)
        (fun S hs => by rw [←(Finset.mem_filter.mp hs).2]; exact (chosen S (sub hs)).2)
        (fun S hs => len S (sub hs)) (fun S hs => (remnant S (sub hs)).le.trans (few S (sub hs)))
        (fun S hs => size S (sub hs))
    · simp only [extra,ite_eq_right early]
      simpa only [ite_eq_right early] using DescentCoset.stride legalG (Finset.mem_Icc.mp hd).1 (by omega) pos (fun S hs => (chosen S (sub hs)).1)
        (fun S hs => by rw [←(Finset.mem_filter.mp hs).2]; exact (chosen S (sub hs)).2)
        (fun S hs => len S (sub hs)) (fun S hs => (remnant S (sub hs)).le.trans (few S (sub hs)))
        (fun S hs => size S (sub hs))

  let A0 := fun d => n-(barrier F n a k d).card
  have mono (d) : A0 (d+1)≤A0 d := by
    have inc : barrier F n a k d⊆barrier F n a k (d+1) := by
      intro x hx
      obtain ⟨mem,ok,lt⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨mem,ok,lt.trans (Nat.lt_succ_self d)⟩
    exact Nat.sub_le_sub_left (Finset.card_le_card inc) n
  have point (d) (hd : d∈D) :
      100*((∑ S∈C d,Defect S)+(∑ x∈Ground n,loss n a k d (zone F x).card))≤
        100*(n*occupancy n a k d)+amount n a k top r ((n-1)/a) d+offer n a k top r ((n-1)/a) d*A0 d := by
    obtain ⟨t,H,p,bill⟩ := (block d hd).2
    have sub : H⊆A := p.sub.trans (Finset.filter_subset _ _)
    have pp : Pivot F H P d t := ⟨sub.trans inF,p.line,p.hit,p.cap⟩
    have lim := (Nat.le_div_iff_mul_le pos).mp (Finset.mem_Icc.mp hd).2
    have fits : d*a<n := by
      have := Nat.mul_pos (Finset.mem_Icc.mp hd).1 pos
      omega
    have small := pivot_bound law (Finset.mem_Icc.mp hd).1 fits pos
      (fun S hs => (chosen S (sub hs)).1) (fun S hs => len S (sub hs))
      (fun S hs => (remnant S (sub hs)).le.trans (few S (sub hs))) pp
    let Z := (∑ S∈C d,Defect S)+(∑ x∈Ground n,loss n a k d (zone F x).card)
    have old : Z≤n*occupancy n a k d+prior n a k top d := by
      unfold Z prior
      unfold fee at bill
      omega
    have fresh : Z≤n*occupancy n a k d+fixedPart n a k d+
        scale n a k d*((n-(barrier F n a k d).card)/d) := by
      have inc : C d⊆A := Finset.filter_subset _ _
      have eq : (∑ S∈C d,Defect S)=∑ S∈C d,(S\P S).card :=
        Finset.sum_congr rfl (fun S hs => (remnant S (inc hs)).symm)
      unfold Z
      rw [eq]
      exact exterior law (inc.trans inF) (Finset.mem_Icc.mp hd).1 fits pos
        (fun S hs => (chosen S (inc hs)).1)
        (fun S hs => by rw [←(Finset.mem_filter.mp hs).2]; exact (chosen S (inc hs)).2)
        (fun S hs => len S (inc hs)) (fun S hs => (remnant S (inc hs)).le.trans (few S (inc hs)))

    exact interpolate (offer n a k top r ((n-1)/a) d) old fresh
  have cost := Finset.sum_le_sum point
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ←Finset.mul_sum,←Finset.mul_sum,Finset.sum_fiberwise_of_maps_to maps Defect] at cost
  have all : (∑ d∈D,A0 d)+(∑ d∈D,(barrier F n a k d).card)=n*((n-1)/a) := by
    rw [←Finset.sum_add_distrib]
    have eq (d) : A0 d+(barrier F n a k d).card=n :=
      Nat.sub_add_cancel ((Finset.card_filter_le ..).trans_eq (ground_card n))
    simp only [eq,Finset.sum_const,smul_eq_mul,D,Nat.card_Icc,Nat.add_sub_cancel,Nat.mul_comm]
  dsimp only [D] at cost all
  rw [VisibleWindow.occupied pos,←total_eq,Finset.sum_comm (t:=Ground n)] at cost
  rw [denial] at all
  simp_rw [←count pos] at cost
  have cut := transfer n a k top r ((n-1)/a) A0 mono
  have eq := congrArg (r * ·) all
  rw [Nat.mul_add] at eq
  omega

#print axioms improved
end
end JSP233.OffsetWindow
