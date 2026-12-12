module

public import Erdos272.Counting.N2000.SplitPivot

@[expose] public section
namespace JSP233.SplitWindow
open StarCompletion APGeometry APCount41 SourceBridge208 FarCapacity112
open CoverWindow (zone zone_sub zone_segment zone_area outside)
open scoped Classical BigOperators
set_option autoImplicit false

open DoubleWindow (Pivot stride single)
open StrideWindow ConcentratedPopulation20258

def discount (n a k w : ℕ) := (
    (if k+2<a then (n-1)/a-(n-w)/(a-k-2) else 0) +
    (if 3*k+3<2*a then second n a k-(n-w)/(2*a-3*k-3) else 0))

theorem count {n a k w : ℕ} (pos : 0<a) :
    discount n a k w=∑ d∈Finset.Icc 1 ((n-1)/a),loss n a k d w := by
  let D := Finset.Icc 1 ((n-1)/a)
  have short : second n a k≤(n-1)/a :=
    Nat.div_le_div_left (by have := min_le_right k (a/2); omega) pos
  unfold discount loss
  rw [Finset.sum_add_distrib,←Finset.sum_filter,←Finset.sum_filter]
  apply congrArg₂ Nat.add
  · split
    · next h =>
      have eq : D.filter (fun d => k+2<a ∧ (n-w)/(a-k-2)<d)=
          Finset.Ioc ((n-w)/(a-k-2)) ((n-1)/a) := by
        have nonneg : 0≤(((n-w)/(a-k-2):ℕ):ℤ) := by positivity
        ext d; simp only [D,Finset.mem_filter,Finset.mem_Icc,Finset.mem_Ioc]; omega
      simp only [←show D=Finset.Icc 1 ((n-1)/a) from rfl,eq,Finset.sum_const,smul_eq_mul,Nat.card_Ioc,mul_one]
    · next h => simp [h]
  · split
    · next h =>
      have eq : D.filter (fun d => 3*k+3<2*a ∧ (n-w)/(2*a-3*k-3)<d ∧ d≤second n a k)=
          Finset.Ioc ((n-w)/(2*a-3*k-3)) (second n a k) := by
        have nonneg : 0≤(((n-w)/(2*a-3*k-3):ℕ):ℤ) := by positivity
        ext d; simp only [D,Finset.mem_filter,Finset.mem_Icc,Finset.mem_Ioc]; omega
      simp only [←show D=Finset.Icc 1 ((n-1)/a) from rfl,eq,Finset.sum_const,smul_eq_mul,Nat.card_Ioc,mul_one]
    · next h => simp [h]

/-- Count all strides at once, using the two shorter ranges for each point. -/
theorem improved {n a k top : ℕ} {A : Finset (Finset ℤ)} {F : Finset (Finset ℤ)}
    (law : Legal (Ground n) F)
    (inF : A⊆F)
    (pos : 0<a) (large : ∀ S∈A,a+1≤MaxAPSize S) (size : ∀ S∈A,S.card≤top)
    (few : ∀ S∈A,Defect S≤k) : (∑ S∈A,Defect S)+second n a k*rebate n a k+ (∑ x∈Ground n, discount n a k (zone F x).card)≤budget n a k top := by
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
  have sum : second n a k*rebate n a k = ∑ d∈D,if d≤second n a k then rebate n a k else 0 := by
    have short : second n a k≤(n-1)/a :=
      Nat.div_le_div_left (by have := min_le_right k (a/2); omega) pos
    have eq : D.filter (fun d => d≤second n a k) = Finset.Icc 1 (second n a k) := by
      ext d; simp only [D,Finset.mem_filter,Finset.mem_Icc]; omega
    rw [←Finset.sum_filter,eq]
    simp
  rw [sum]
  let C := fun d => A.filter (fun S => step S=d)
  let fee := fun d => (∑ S∈C d,Defect S)+(if d≤second n a k then rebate n a k else 0)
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
    exact stride legalG (Finset.mem_Icc.mp hd).1 (by omega) pos (fun S hs => (chosen S (sub hs)).1)
      (fun S hs => by rw [←(Finset.mem_filter.mp hs).2]; exact (chosen S (sub hs)).2)
      (fun S hs => len S (sub hs)) (fun S hs => (remnant S (sub hs)).le.trans (few S (sub hs)))
      (fun S hs => size S (sub hs))
  simp_rw [count pos]
  rw [Finset.sum_comm (s:=Ground n)]
  change _≤∑ d∈D,perStride n a k top d
  rw [←Finset.sum_fiberwise_of_maps_to maps Defect,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro d hd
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
  change fee d+(∑ x∈Ground n,loss n a k d (zone F x).card)≤_
  omega

#print axioms improved
end JSP233.SplitWindow
