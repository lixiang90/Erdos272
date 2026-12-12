module

public import Erdos272.Counting.N6500.RowMarks

@[expose] public section
namespace JSP233.SlideWindow
open DoubleWindow (Pivot stride single)
open RowWindow (paired settle saving)
open StrideWindow
open StarCompletion APGeometry SourceBridge208 FarCapacity112 ConcentratedPopulation20258
open scoped Classical BigOperators
set_option autoImplicit false

/-- Sum over one actual maximum core per member. Retain the actual
pivot charges until both members of each eligible pair have been counted. -/
theorem improved {n a k top : ℕ} {A : Finset (Finset ℤ)} (legal : Legal (Ground n) A)
    (pos : 0<a) (large : ∀ S∈A,a+1≤MaxAPSize S) (size : ∀ S∈A,S.card≤top)
    (few : ∀ S∈A,Defect S≤k) : (∑ S∈A,Defect S)+second n a k*rebate n a k+saving n a k top≤budget n a k top := by
  classical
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
  change _≤∑ d∈D,perStride n a k top d
  rw [←Finset.sum_fiberwise_of_maps_to maps Defect,←Finset.sum_add_distrib]
  apply settle pos fee (perStride n a k top) (fun d hd => (block d hd).1)
  intro d hp fit high
  have fits : d*a<n := by rw [Nat.mul_assoc] at fit; omega
  obtain ⟨t,H,p,bill⟩ := (block d (Finset.mem_Icc.mpr
    ⟨hp,(Nat.le_div_iff_mul_le pos).mpr (by omega)⟩)).2
  obtain ⟨u,J,q,bill'⟩ := (block (2*d) (Finset.mem_Icc.mpr
    ⟨by omega,(Nat.le_div_iff_mul_le pos).mpr (by omega)⟩)).2
  have lift {e L v} (w : Pivot (C e) L P e v) : Pivot A L P e v :=
    ⟨w.sub.trans (Finset.filter_subset _ _),w.line,w.hit,w.cap⟩
  have cut := paired legal size (fun S hs => (chosen S hs).1) len
    (fun S hs => (remnant S hs).le.trans (few S hs)) (lift p) (lift q) high (by
      intro S hs T ht eq
      have i := (Finset.mem_filter.mp (p.sub hs)).2
      have j := (Finset.mem_filter.mp (q.sub ht)).2
      subst T; omega)
  have le := Nat.mul_le_mul_left d (Nat.sub_le (2*a) (min k (a/2)))
  have occ : occupancy n a k d=2 := by
    have eq : d*(2*a)=2*d*a := by ring
    simp [occupancy,fits,show d*(2*a-min k (a/2))<n by omega]
  have j : 1≤occupancy n a k (2*d) := by simp [occupancy,fit]
  have ge := Nat.mul_le_mul_left n j
  rw [occ] at bill
  omega

#print axioms improved
end JSP233.SlideWindow
