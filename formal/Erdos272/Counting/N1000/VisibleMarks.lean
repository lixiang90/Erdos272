module

public import Erdos272.Arithmetic.N1000.VisibleBlend

@[expose] public section
namespace JSP233.VisibleWindow
open SplitWindow (pivot_bound loss discount count)
open StarCompletion APGeometry APCount41 SourceBridge208 FarCapacity112
open CoverWindow (zone zone_sub)
open scoped Classical BigOperators
set_option autoImplicit false
open DoubleWindow (Pivot single)
open StrideWindow ConcentratedPopulation20258
open TwinMarks (extra)

noncomputable section
def denied (n a k w : ℕ) := if k+2<a then (n-1)/a-(n-w)/(a-k-2) else 0

theorem denial {F : Finset (Finset ℤ)} (n a k : ℕ) :
    (∑ d∈Finset.Icc 1 ((n-1)/a),(barrier F n a k d).card)=
      ∑ x∈Ground n,denied n a k (zone F x).card := by
  have eq (d) : (barrier F n a k d).card=
      ∑ x∈Ground n, if k+2<a ∧ (n-(zone F x).card)/(a-k-2)<d then 1 else 0 := by
    rw [←Finset.sum_filter,Finset.sum_const,smul_eq_mul,Nat.mul_one]
    apply congrArg Finset.card
    ext x
    unfold barrier
    rw [Finset.mem_filter,Finset.mem_filter]
    rfl
  simp_rw [eq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  rw [←Finset.sum_filter,Finset.sum_const,smul_eq_mul,Nat.mul_one]
  unfold denied
  split
  · next good =>
    have e : (Finset.Icc 1 ((n-1)/a)).filter
        (fun d => k+2<a ∧ (n-(zone F x).card)/(a-k-2)<d)=
        Finset.Ioc ((n-(zone F x).card)/(a-k-2)) ((n-1)/a) := by
      have nonneg : 0≤(((n-(zone F x).card)/(a-k-2):ℕ):ℤ) := by positivity
      ext d
      simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_Ioc]
      omega
    rw [e,Nat.card_Ioc]
  · next no => simp [no]

theorem occupied {n a k : ℕ} (pos : 0<a) :
    (∑ d∈Finset.Icc 1 ((n-1)/a),occupancy n a k d)=(n-1)/a+second n a k := by
  let D := Finset.Icc 1 ((n-1)/a)
  have short : second n a k≤(n-1)/a :=
    Nat.div_le_div_left (by have := min_le_right k (a/2); omega) pos
  have eq : D.filter (fun d => d≤second n a k) = Finset.Icc 1 (second n a k) := by
    ext d; simp only [D,Finset.mem_filter,Finset.mem_Icc]; omega
  have inc (d) (hd : d∈D) : occupancy n a k d=1+(if d≤second n a k then 1 else 0) := by
    obtain ⟨p,h⟩ := Finset.mem_Icc.mp hd
    have ht := (Nat.le_div_iff_mul_le pos).mp h
    have f := Nat.mul_pos p pos
    have sec : d≤second n a k ↔ d*(2*a-min k (a/2))<n := by
      unfold second
      rw [Nat.le_div_iff_mul_le (by have := min_le_right k (a/2); omega)]
      omega
    simp [occupancy,sec,show d*a<n by omega]
  rw [Finset.sum_congr rfl inc,Finset.sum_add_distrib,←Finset.sum_filter,eq]
  simp [D]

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
  have point (d) (hd : d∈D) :
      100*((∑ S∈C d,Defect S)+(∑ x∈Ground n,loss n a k d (zone F x).card))+
        r*(barrier F n a k d).card≤100*(n*occupancy n a k d)+amount n a k top r d+r*n := by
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
    have lim : (barrier F n a k d).card≤n :=
      (Finset.card_filter_le ..).trans_eq (ground_card n)
    have h := interpolate r old fresh
    rw [Nat.mul_sub] at h
    have := Nat.mul_le_mul_left r lim
    unfold Z at h
    unfold amount
    omega
  have cost := Finset.sum_le_sum point
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,
    Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,
    Finset.sum_const,smul_eq_mul,Finset.sum_fiberwise_of_maps_to maps Defect] at cost
  dsimp only [D] at cost
  rw [denial,occupied pos,←total_eq,Finset.sum_comm (t:=Ground n)] at cost
  simp_rw [←count pos] at cost
  simpa only [Nat.card_Icc,Nat.add_sub_cancel,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using cost

#print axioms improved
end
end JSP233.VisibleWindow
