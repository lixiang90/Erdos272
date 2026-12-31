module

public import Erdos272.Graded.N400.GradeSlots

@[expose] public section
namespace JSP233.GradeTwice
open StarCompletion APGeometry APCount41 SourceBridge208 FarCapacity112
open StrideWindow ConcentratedPopulation20258 FirstSparseCut20258
open GradeSolo (marked)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {n d a k m : ℕ} {F A B : Finset (Finset ℤ)} {P : Finset ℤ → Finset ℤ}
  {S T : Finset ℤ} {t x c : ℤ}

def slots (n : ℕ) (A : Finset (Finset ℤ)) (P : Finset ℤ → Finset ℤ) (x : ℤ) :=
  (if x∈used n A P then 1 else 0)+(if x∈twice n A P then 1 else 0)

theorem sumSlots (n : ℕ) (A : Finset (Finset ℤ)) (P : Finset ℤ → Finset ℤ) :
    (∑ x∈Ground n,slots n A P x)=(used n A P).card+(twice n A P).card := by
  have u : used n A P⊆Ground n := Finset.filter_subset _ _
  have v : twice n A P⊆Ground n := Finset.filter_subset _ _
  have eq (J : Finset ℤ) (h : J⊆Ground n) :
      (Ground n).filter (fun x => x∈J)=J := by
    ext x; simp only [Finset.mem_filter,and_iff_right_of_imp (fun hx => h hx)]
  simp only [slots,Finset.sum_add_distrib,←Finset.sum_filter,eq _ u,eq _ v,
    Finset.sum_const,smul_eq_mul,mul_one]

theorem allotted (gx : x∈Ground n) (inc : B⊆marked A P x) (all : ∀ S∈B,t∈P S)
    (two : B.card≤2) : B.card≤slots n A P x := by
  by_cases ne : B.Nonempty
  swap
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]
  have ux : x∈used n A P := Finset.mem_filter.mpr ⟨gx,ne.mono inc⟩
  unfold slots
  rw [ite_eq_left ux]
  by_cases top : B.card≤1
  · omega
  obtain ⟨S,s,T,u,h⟩ := Finset.one_lt_card.mp (not_le.mp top)
  have v : x∈twice n A P := Finset.mem_filter.mpr
    ⟨gx,S,inc s,T,inc u,h,t,Finset.mem_inter.mpr ⟨all S s,all T u⟩⟩
  rw [ite_eq_left v]
  exact two

theorem Line.sys (b : Line F a 1 d A P) (law : Legal (Ground n) F) :
    GradeSolo.System (Ground n) A P := by
  have nt (S) (hs : S∈A) := isAP_nonempty (b.core S hs).2.1
  refine ⟨fun S hs => (b.core S hs).1.trans (law.1 S (b.sub hs)),nt,?_,b.few,?_⟩
  · intro S hs T ht
    by_cases eq : S=T
    · subst T; simpa using (nt S hs).mono (b.core S hs).1
    exact isAP_nonempty (law.2 S (b.sub hs) T (b.sub ht) eq)
  intro S s T h x mark hit
  have ne : T≠S := by rintro rfl; exact (Finset.mem_sdiff.mp mark).2 hit
  obtain ⟨_,hp⟩ := b.step T h
  obtain ⟨_,hq⟩ := b.step S s
  rw [Finset.inter_comm]
  exact overlap law (b.sub h) (b.sub s) ne (b.core T h).1 (b.core S s) hp hq dvd_rfl
    ((b.core T h).1 hit) mark (b.few S s)

def allowance (n a m d : ℕ) :=
  max m (min m (2+(n-1)/d/(a+1))+8)*occupancy n a 1 d

/-- A member missing x meets each core marked x. Its own exterior
can account for at most one site's occupancy. All other cores must
be on its line, so the single-line bound suffices. -/
private theorem localCap (law : Legal (Ground n) F) (b : Line F a 1 d A P)
    {o : ℕ}
    (pair : ∀ t x,((A.filter (fun S => t∈P S)).filter fun S => x∈S\P S).card≤o)
    (x : ℤ) (ht : T∈A) (miss : x∉T) :
    (marked A P x).card≤(2+(n-1)/d/(a+1))*o := by
  have top (S) (hs : S∈A) : (P S).card≤n :=
    (Finset.card_le_card ((b.core S hs).1.trans (law.1 S (b.sub hs)))).trans_eq (ground_card n)
  have fee := GradeContact.contacts (fun S hs => (b.core S hs).1.trans (law.1 S (b.sub hs)))
    b.step b.large top b.few pair x T ht
  rw [Finset.filter_true_of_mem] at fee
  · let j := (n-1)/d
    have step : j+1≤(j/(a+1)+1)*(a+1) :=
      Nat.succ_le_of_lt ((Nat.lt_mul_div_succ j (by omega : 0<a+1)).trans_le (Nat.mul_comm ..).le)
    have ratio : o*(j+1)/(a+1)≤o*(j/(a+1)+1) := by
      apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul (by omega : 0<a+1),Nat.succ_mul,Nat.mul_assoc]
      exact (Nat.mul_le_mul_left o step).trans_lt (by omega)
    apply fee.trans
    unfold GradeContact.overlap
    rw [one_mul,Nat.add_mul,two_mul]
    unfold j at ratio
    rw [Nat.mul_add o (_/(a+1)) 1,mul_one,Nat.mul_comm o (_/(a+1))] at ratio
    omega
  intro S hs
  obtain ⟨s,sx⟩ := Finset.mem_filter.mp hs
  obtain ⟨y,h⟩ := (b.sys law).meet T ht S s
  obtain ⟨yt,ys⟩ := Finset.mem_inter.mp h
  refine ⟨y,Finset.mem_inter.mpr ⟨yt,?_⟩⟩
  by_contra no
  exact miss ((Finset.card_le_one.mp (b.few S s) _ (Finset.mem_sdiff.mpr ⟨ys,no⟩) _ sx) ▸ yt)

/-- Keep both slots only for marks witnessed by two intersecting cores.
The solo exception argument already pays for everything else. -/
theorem single (law : Legal (Ground n) F) (cut : Cut n F m c T) (b : Line F a 1 d A P)
    (pos : 0<d) (fits : d*a<n) (big : 0<a) :
    ∑ S∈A,(S\P S).card≤(used n A P).card+(twice n A P).card+allowance n a m d := by
  let o := occupancy n a 1 d
  let w := fun x => o-slots n A P x
  have pair := (GradeContact.occupy (A:=A) (P:=P)
    ⟨fun S hs => law.1 S (b.sub hs),fun S hs T ht => law.2 S (b.sub hs) T (b.sub ht)⟩
    pos fits big b.core b.step b.large b.few).1
  have core := b.sys law
  obtain ⟨f,l⟩ := GradeSolo.lines core.sub b.step
  have point (x) (hx : x∈Ground n) (B) (inc : B⊆marked A P x) (t : ℤ)
      (atPt : ∀ S∈B,t∈P S) : B.card+w x≤o := by
    have base : B.card≤o := by
      apply (Finset.card_le_card ?_).trans (pair t x)
      intro S hs
      obtain ⟨s,h⟩ := Finset.mem_filter.mp (inc hs)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨s,atPt S hs⟩,h⟩
    have lim : o≤2 := by unfold o occupancy;split_ifs <;> omega
    have := allotted hx inc atPt (base.trans lim)
    unfold w
    omega
  let r := min m (2+(n-1)/d/(a+1))
  have outer := GradeOmit.outer law cut b.sub b.few pair
  have cost : (∑ x∈Ground n,((marked A P x).card+w x))≤
      (Ground n).card*o+allowance n a m d := by
    by_cases shared : ∃ x : ℤ,∀ S∈A,x∈S
    · obtain ⟨x,common⟩ := shared
      have term (y) (gy : y∈Ground n) :
          (marked A P y).card+w y≤o+(if y=x then m*o else 0) := by
        by_cases eq : y=x
        · rw [ite_eq_left eq]
          have h : (marked A P y).card≤m*o := outer y
          have le : w y≤o := Nat.sub_le ..
          omega
        rw [ite_eq_right eq,Nat.add_zero]
        apply point y gy _ (Finset.Subset.refl _) x
        intro S hs
        obtain ⟨s,sy⟩ := Finset.mem_filter.mp hs
        by_contra no
        exact eq (Finset.card_le_one.mp (b.few S s) y sy x
          (Finset.mem_sdiff.mpr ⟨common S s,no⟩))
      have sum := Finset.sum_le_sum term
      rw [Finset.sum_add_distrib (f:=fun _ => o),Finset.sum_const,smul_eq_mul,Finset.sum_ite_eq'] at sum
      refine sum.trans (Nat.add_le_add_left ?_ _)
      split
      · exact Nat.mul_le_mul_right o (le_max_left _ _)
      exact Nat.zero_le _
    push Not at shared
    have cap (x) : (marked A P x).card≤r*o := by
      obtain ⟨T,ht,no⟩ := shared x
      unfold r
      rcases le_total m (2+(n-1)/d/(a+1)) with l|l
      · rw [min_eq_left l]; exact outer x
      rw [min_eq_right l]; exact localCap law b pair x ht no
    exact (GradeSolo.count core l w cap point).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right o (le_max_right ..)) _)
  rw [Finset.sum_add_distrib] at cost
  have gain := Finset.sum_le_sum (s:=Ground n) (f:=fun _ => o)
    (g:=fun x => w x+slots n A P x) (fun x _ => by unfold w;omega)
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,sumSlots] at gain
  rw [ResidualPool208.incidence_identity A (Ground n) (fun S => S\P S)
    (fun S hs => Finset.sdiff_subset.trans (law.1 S (b.sub hs)))]
  unfold marked at cost
  unfold o at gain cost
  omega

theorem facing (law : Legal (Ground n) F) (b : Line F a k d A P)
    (u : Line F a k (2*d) B P) (dis : Disjoint A B) (pos : 0<k) (big : 3*k+2≤a)
    (hx : x∈twice n A P∩used n B P) :
    ∃ S∈marked A P x,∃ T∈marked B P x,Apart (order n d) (P S) (P T) := by
  obtain ⟨i,j⟩ := Finset.mem_inter.mp hx
  obtain ⟨_,S,s,T,h,ne,t,inter⟩ := Finset.mem_filter.mp i
  obtain ⟨V,v⟩ := (Finset.mem_filter.mp j).2
  obtain ⟨ps,pt⟩ := Finset.mem_inter.mp inter
  obtain ⟨sa,sx⟩ := Finset.mem_filter.mp s
  obtain ⟨ta,tx⟩ := Finset.mem_filter.mp h
  obtain ⟨vb,vx⟩ := Finset.mem_filter.mp v
  have hp := b.atPoint sa ps
  have hr := b.atPoint ta pt
  obtain ⟨w,wp⟩ := isAP_nonempty (u.core V vb).2.1
  have hq := u.atPoint vb wp
  simp only [Nat.cast_mul,Nat.cast_ofNat] at hq
  have lt := overlap law (b.sub sa) (b.sub ta) ne (b.core S sa).1 (b.core T ta)
    hp hr dvd_rfl (Finset.mem_sdiff.mp sx).1 tx (b.few T ta)
  have cap {U} (m : U∈marked A P x) (ap : APAt (d:ℤ) t (P U)) : (P U∩P V).card≤k+1 := by
    obtain ⟨ha,mx⟩ := Finset.mem_filter.mp m
    exact overlap law (b.sub ha) (u.sub vb) (by rintro rfl;exact Finset.disjoint_left.mp dis ha vb)
      (b.core U ha).1 (u.core V vb) ap hq (dvd_mul_left ..) (Finset.mem_sdiff.mp mx).1 vx (u.few V vb)
  have len := Nat.add_le_add_right big 1
  rcases separate hp hr hq ps pt wp pos (len.trans (b.large S sa)) (len.trans (b.large T ta))
    (len.trans (u.large V vb)) lt (cap s hp) (cap h hr) ((b.core S sa).1.trans (law.1 S (b.sub sa)))
    ((u.core V vb).1.trans (law.1 V (u.sub vb))) with e|e
  · exact ⟨S,s,V,v,e⟩
  exact ⟨T,h,V,v,e⟩

theorem clash (law : Legal (Ground n) F) (b : Line F a 1 d A P)
    (u : Line F a 1 (2*d) B P) (dis : Disjoint A B) (big : 5≤a) :
    (twice n A P∩used n B P).card≤10 := by
  have meet : ∀ S∈A,∀ T∈B,(S∩T).Nonempty := fun S s T h =>
    isAP_nonempty (law.2 S (b.sub s) T (u.sub h)
      (by rintro rfl;exact Finset.disjoint_left.mp dis s h))
  exact ten (b.sys law) (u.sys law) meet (order n d)
    (Finset.inter_subset_left.trans (Finset.filter_subset ..))
    (fun _ hx => facing law b u dis (by decide) big hx)

end JSP233.GradeTwice
