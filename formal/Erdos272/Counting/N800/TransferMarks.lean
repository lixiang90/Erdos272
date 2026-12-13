module

public import Erdos272.Counting.N950.MarginMarks

@[expose] public section
namespace JSP233.TransferWindow
open VisibleWindow (blend prior barrier scale fixedPart denied interpolate denial)
open StarCompletion APGeometry APCount41 SourceBridge208 FarCapacity112
open CoverWindow (zone zone_sub)
open scoped Classical BigOperators
set_option autoImplicit false
open DoubleWindow (Pivot single)
open StrideWindow ConcentratedPopulation20258
open TwinMarks (extra)


open MarginWindow (discount count loss pivot_bound exterior)

/-- Move the first h rates to the next h strides.  A site available
at a larger stride was also available at every smaller stride. -/
def shift (h r d : ℕ) := if d≤h then 0 else if d≤2*h then 2*r else r

private theorem transfer (h r : ℕ) (A : ℕ → ℕ) (mono : ∀ d,A (d+1)≤A d) (D : ℕ) :
    (∑ d∈Finset.Icc 1 D,shift h r d*A d) ≤ r*(∑ d∈Finset.Icc 1 D,A d) := by
  suffices (∑ d∈Finset.Icc 1 D,shift h r d*A d) + min D (2*h-D)*(r*A D)
      ≤ r*(∑ d∈Finset.Icc 1 D,A d) by omega
  induction D with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
    have eq : shift h r (d+1)+min (d+1) (2*h-(d+1))*r=min d (2*h-d)*r+r := by
      unfold shift
      split_ifs
      · rw [show min (d+1) (2*h-(d+1))=min d (2*h-d)+1 by omega, Nat.add_mul]
        omega
      · rw [show min d (2*h-d)=min (d+1) (2*h-(d+1))+1 by omega, Nat.add_mul]
        omega
      · rw [show min d (2*h-d)=min (d+1) (2*h-(d+1)) by omega]
        omega
    have le := Nat.mul_le_mul_left (min d (2*h-d)) (Nat.mul_le_mul_left r (mono d))
    have step := congrArg (· * A (d+1)) eq
    simp only [Nat.add_mul,Nat.mul_assoc] at step
    rw [Nat.mul_add]
    omega

def width (k : ℕ) := if k≤2 then 7 else if k=3 then 8 else 10

def amount (n a k top r d : ℕ) :=
  blend (prior n a k top d) (fixedPart n a k d) (scale n a k d) (shift (width k) r d) d

def total (n a k top r : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => total n a k top r d+amount n a k top r (d+1)

theorem total_eq (n a k top r D : ℕ) :
    total n a k top r D=∑ d∈Finset.Icc 1 D,amount n a k top r d := by
  induction D with
  | zero => simp [total]
  | succ d ih => rw [total,Finset.sum_Icc_succ_top (by omega),ih]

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
        100*(n*occupancy n a k d)+amount n a k top r d+shift (width k) r d*A0 d := by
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

    exact interpolate (shift (width k) r d) old fresh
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
  have cut := transfer (width k) r A0 mono ((n-1)/a)
  have eq := congrArg (r * ·) all
  rw [Nat.mul_add] at eq
  omega

#print axioms improved
end
end JSP233.TransferWindow
