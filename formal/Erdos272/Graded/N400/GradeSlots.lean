module

public import Erdos272.Graded.N400.GradeSeparated
public import Erdos272.Graded.N400.GradeOmit
import all Erdos272.Counting.N750.SpanJoint
import all Erdos272.Certificates.N750.SpanCredit

@[expose] public section
namespace JSP233.GradeTwice
open StarCompletion APGeometry APCount41 SourceBridge208 FarCapacity112
open StrideWindow ConcentratedPopulation20258 SpanWindow
open GradeSolo (marked)
open CoverWindow (zone zone_segment zone_sub outside)
open SplitWindow (missed)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- The first use of a slot and the charge for a forbidden slot have
already been combined into x. Send the second use at d to slot 2d. -/
theorem shift {n D E : ℕ} (x y q : ℕ → ℕ)
    (first : ∀ d∈Finset.Icc 1 D,x d≤n)
    (second : ∀ d∈Finset.Icc 1 D,y d≤n ∧ (E<d → y d=0))
    (both : ∀ d∈Finset.Icc 1 (D/2),x (2*d)+y d≤n+q d) :
    (∑ d∈Finset.Icc 1 D,x d)+(∑ d∈Finset.Icc 1 D,y d)≤
      n*D+(∑ d∈Finset.Icc 1 (D/2),q d)+n*(E-D/2) := by
  let U := Finset.Icc 1 D
  let V := Finset.Icc 1 (D/2)
  let g := fun d => n-x d
  have unused : (∑ d∈U,x d)+(∑ d∈U,g d)=n*D := by
    rw [←Finset.sum_add_distrib,Finset.sum_congr rfl
      (show ∀ d∈U,x d+g d=n from fun d hd => Nat.add_sub_of_le (first d hd))]
    simp [U,smul_eq_mul,mul_comm]
  have sub : V.image (2*·)⊆U := by
    intro i hi
    obtain ⟨d,h,rfl⟩ := Finset.mem_image.mp hi
    have := Finset.mem_Icc.mp h
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have credit := Finset.sum_le_sum_of_subset (f:=g) sub
  rw [Finset.sum_image (by intro i _ j _ e;change 2*i=2*j at e;omega)] at credit
  have cap (d) (hd : d∈U) :
      y d≤(if d≤D/2 then g (2*d)+q d else 0)+(if D/2<d ∧ d≤E then n else 0) := by
    have h := second d hd
    by_cases p : d≤D/2
    · have := both d (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd).1,p⟩)
      unfold g
      rw [ite_eq_left p]
      omega
    split_ifs <;> omega
  have main := Finset.sum_le_sum cap
  rw [Finset.sum_add_distrib,←Finset.sum_filter,←Finset.sum_filter,
      Finset.sum_const,smul_eq_mul] at main
  have eq : U.filter (fun d => d≤D/2)=V := by
    ext; simp only [U,V,Finset.mem_filter,Finset.mem_Icc]; omega
  have bound : (U.filter (fun d => D/2<d ∧ d≤E)).card≤E-D/2 := by
    apply le_trans (b:=(Finset.Icc (D/2+1) E).card) (Finset.card_le_card ?_)
    · rw [Nat.card_Icc];omega
    intro i hi
    have := (Finset.mem_filter.mp hi).2
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  rw [eq,Finset.sum_add_distrib] at main
  have := Nat.mul_le_mul_right n bound
  rw [Nat.mul_comm n (E-D/2)]
  change (∑ d∈U,x d)+(∑ d∈U,y d)≤n*D+(∑ d∈V,q d)+(E-D/2)*n
  omega

variable {n d k a : ℕ} {F A B : Finset (Finset ℤ)} {P : Finset ℤ → Finset ℤ}
  {S T : Finset ℤ} {t x : ℤ}

def used (n : ℕ) (A : Finset (Finset ℤ)) (P : Finset ℤ → Finset ℤ) :=
  (Ground n).filter fun x => (marked A P x).Nonempty

def twice (n : ℕ) (A : Finset (Finset ℤ)) (P : Finset ℤ → Finset ℤ) :=
  (Ground n).filter fun x =>
    ∃ S∈marked A P x,∃ T∈marked A P x,S≠T ∧ (P S∩P T).Nonempty

structure Line (F : Finset (Finset ℤ)) (a k d : ℕ)
    (A : Finset (Finset ℤ)) (P : Finset ℤ → Finset ℤ) : Prop where
  sub : A⊆F
  core : ∀ S∈A,MaximumAPCore S (P S)
  step : ∀ S∈A,∃ p,APAt (d:ℤ) p (P S)
  large : ∀ S∈A,a+1≤(P S).card
  few : ∀ S∈A,(S\P S).card≤k

theorem Line.atPoint (b : Line F a k d A P) (s : S∈A) (p : t∈P S) :
    APAt (d:ℤ) t (P S) := by
  obtain ⟨_,h⟩ := b.step S s
  exact apAt_rebase h p

theorem vacant (law : Legal (Ground n) F) (b : Line F a k d A P) (pos : 0<d) (fits : d*a<n) :
    Disjoint (used n A P) (barrier F n a k d) := by
  apply Finset.disjoint_left.mpr
  intro x hx
  obtain ⟨_,S,s⟩ := Finset.mem_filter.mp hx
  obtain ⟨sa,h⟩ := Finset.mem_filter.mp s
  obtain ⟨t,ht⟩ := isAP_nonempty (b.core S sa).2.1
  exact absent law (b.sub sa) pos fits (b.core S sa) (b.atPoint sa ht) ht (b.large _ sa) (b.few _ sa) h

theorem secondUse (law : Legal (Ground n) F) (b : Line F a k d A P)
    (pos : 0<d) (fits : d*a<n) (big : 3*k+2≤a) (hx : x∈twice n A P) :
    d≤second n a k ∧ x∉barrier F n a k (2*d) := by
  obtain ⟨gx,S,s,T,h,ne,t,inter⟩ := Finset.mem_filter.mp hx
  obtain ⟨ps,pt⟩ := Finset.mem_inter.mp inter
  obtain ⟨sa,i⟩ := Finset.mem_filter.mp s
  obtain ⟨ta,j⟩ := Finset.mem_filter.mp h
  have pair := (GradeContact.occupy (A:=A) (P:=P)
    ⟨fun S hs => law.1 S (b.sub hs),fun S hs T ht => law.2 S (b.sub hs) T (b.sub ht)⟩
    pos fits (by omega) b.core b.step b.large b.few).1 t x
  have two : 1<((A.filter (fun S => t∈P S)).filter (fun S => x∈S\P S)).card :=
    Finset.one_lt_card.mpr ⟨S,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨sa,ps⟩,i⟩,
    T,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ta,pt⟩,j⟩,ne⟩
  constructor
  · have two' := two.trans_le pair
    unfold occupancy at two'
    unfold second
    rw [Nat.le_div_iff_mul_le (by have := min_le_right k (a/2);omega)]
    split_ifs at two' <;> omega
  intro hit
  obtain ⟨_,r,h⟩ := Finset.mem_filter.mp hit
  let I := zone F x
  have pw : 0<I.card := Finset.card_pos.mpr ⟨x,Finset.mem_insert_self ..⟩
  have hp := b.atPoint sa ps
  have hq := b.atPoint ta pt
  have left := missed law (b.sub sa) (b.core S sa) hp (b.large S sa) (b.few S sa) i
  have right := missed law (b.sub ta) (b.core T ta) hq (b.large T ta) (b.few T ta) j
  have cap := overlap law (b.sub sa) (b.sub ta) ne (b.core S sa).1 (b.core T ta)
    hp hq dvd_rfl (Finset.mem_sdiff.mp i).1 j (b.few T ta)
  have inc (U) (hu : U∈A) := (b.core U hu).1.trans (law.1 U (b.sub hu))
  have room := outside pw pos (inc S sa ps) (Finset.union_subset (inc S sa) (inc T ta)) (by
    intro z hz
    rcases Finset.mem_union.mp hz with hs|ht
    · exact apAt_dvd_sub hp ps hs
    · exact apAt_dvd_sub hq pt ht)
    (zone_sub law gx) le_rfl (zone_segment F x)
  have bound := SpanWindow.joint (zone_segment F x) hp hq (b.large S sa) (b.large T ta) cap left right
  have lo : SpanArea.trim (cutoff n a k) I.card≤I.card := by unfold SpanArea.trim; split <;> omega
  have up : 2*radius n a k≤2*a-2*k-2 := by unfold radius;split <;> omega
  have lt := (Nat.div_lt_iff_lt_mul r).mp h
  rw [show 2*d*radius n a k=d*(2*radius n a k) by ring] at lt
  have q := Nat.mul_le_mul_left d up
  have more := (Nat.div_lt_iff_lt_mul pos).mpr (show n-I.card<(2*a-2*k-2)*d by
    rw [Nat.mul_comm];change n-SpanArea.trim (cutoff n a k) I.card<d*(2*radius n a k) at lt; omega)
  omega

end JSP233.GradeTwice
