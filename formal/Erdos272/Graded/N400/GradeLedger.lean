module

public import Erdos272.Graded.N400.GradeOmit
import all Erdos272.Counting.N750.SpanMarks

@[expose] public section
namespace JSP233.GradeContact
open SpanWindow StrideWindow ConcentratedPopulation20258
open StarCompletion APGeometry APCount41 SourceBridge208 FarCapacity112 APClasses88404
open OffsetWindow (offer)
open VisibleWindow (blend scale interpolate)
open DoubleWindow (single)
open CoverWindow (zone)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1900000

/-- Preserve the allocation across strides. Only the two endpoint
costs of each interpolation have changed. -/
def amount (n a k b r D d : ℕ) :=
  blend (full n a b k d) (exterior n a b k d) (scale n a k d) (offer n a k b r D d) d

def total (n a k b r D : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => total n a k b r D j+amount n a k b r D (j+1)

private theorem total_eq (n a k b r D i : ℕ) :
    total n a k b r D i=∑ d∈Finset.Icc 1 i,amount n a k b r D d := by
  induction i with
  | zero => simp [total]
  | succ i ih => rw [total,ih,Finset.sum_Icc_succ_top (by omega)]

def spent (n a k b r w : ℕ) :=
  GradeOmit.priceAt n a k r w (total n a k b r ((n-1)/a) ((n-1)/a))

theorem improved {n a k b : ℕ} {A : Finset (Finset ℤ)} {F : Finset (Finset ℤ)}
    (law : Legal (Ground n) F)
    (inF : A⊆F)
    (pos : 0<a) (large : ∀ S∈A,a+1≤MaxAPSize S) (size : ∀ S∈A,MaxAPSize S≤b)
    (few : ∀ S∈A,Defect S≤k) (r w : ℕ) :
    100*(w*(∑ S∈A,Defect S))+credit n a k r w*(StepAP F 1).card≤spent n a k b r w := by
  apply GradeOmit.costAt law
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
  let A0 := fun d => n-(barrier F n a k d).card
  have mono (d) : A0 (d+1)≤A0 d := by
    have inc : barrier F n a k d⊆barrier F n a k (d+1) := by
      intro x hx
      obtain ⟨mem,ok,lt⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨mem,ok,lt.trans (Nat.lt_succ_self d)⟩
    exact Nat.sub_le_sub_left (Finset.card_le_card inc) n
  have point (d) (hd : d∈D) :
      100*((∑ S∈C d,Defect S)+(∑ x∈Ground n,loss n a k d (zone F x).card))≤
        100*(n*occupancy n a k d)+amount n a k b r ((n-1)/a) d+offer n a k b r ((n-1)/a) d*A0 d := by
    have lim := (Nat.le_div_iff_mul_le pos).mp (Finset.mem_Icc.mp hd).2
    have fits : d*a<n := by
      have := Nat.mul_pos (Finset.mem_Icc.mp hd).1 pos
      omega
    have inc : C d⊆A := Finset.filter_subset _ _
    have eq : (∑ S∈C d,Defect S)=∑ S∈C d,(S\P S).card :=
      Finset.sum_congr rfl (fun S hs => (remnant S (inc hs)).symm)
    rw [eq]
    obtain ⟨old,fresh⟩ := stride (a:=a) law (inc.trans inF) (Finset.mem_Icc.mp hd).1 fits pos
      (fun S hs => (chosen S (inc hs)).1)
      (fun S hs => by rw [←(Finset.mem_filter.mp hs).2]; exact (chosen S (inc hs)).2)
      (fun S hs => len S (inc hs))
      (fun S hs => (card S (inc hs)).le.trans (size S (inc hs)))
      (fun S hs => (remnant S (inc hs)).le.trans (few S (inc hs)))
    exact interpolate (offer n a k b r ((n-1)/a) d) old fresh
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
  have cut := transfer n a k b r ((n-1)/a) A0 mono
  have eq := congrArg (r * ·) all
  rw [Nat.mul_add] at eq
  omega

end JSP233.GradeContact
