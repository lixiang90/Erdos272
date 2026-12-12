module

public import Erdos272.Counting.N5000.EdgeFailure
public import Erdos272.Counting.N5000.EdgeWeight
public import Erdos272.Core.AnchorCompletion38
public import Erdos272.Counting.N65968.FullSurplus65968
public import Erdos272.Global.N20258.FirstSparseCut20258

@[expose] public section
namespace JSP233.EdgeWindow
open StarCompletion APGeometry APCount41
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

open SourceBridge208

/-- Count labels instead of sites. A label records one missing divisor or
an incident prime and a choice of side. -/
theorem count_bad {g : ℕ} {x y : ℤ} {A : Finset (Finset ℤ)}
    (gap : y-x=(g:ℤ)) (gp : 0<g)
    (left : ∀ S∈A,x∈S) (right : ∀ S∈A,y∈S) (bad : ∀ S∈A,¬IsAP S)
    (pair : ∀ S∈A,∀ T∈A,S≠T → IsAP (S∩T))
    (seen : ∀ S∈A,∀ z∈S,∃ d, Contains x y g S d ∧ (d:ℤ)∣z-x ∧ Reach x z d S) :
    A.card≤cost g 1 2 := by
  classical
  let fail (t p : ℕ) (side : Bool) := A.filter (fun S => Break x y S t p side)
  let tails (t p : ℕ) := fail t p true ∪ fail t p false
  let block (t : ℕ) := A.filter (fun S => Missing x y g S t) ∪ t.primeFactors.biUnion (tails t)
  have sub : A⊆g.divisors.biUnion block := by
    intro S hs
    obtain ⟨t,tg,ev⟩ := obstruction gp (left S hs) (bad S hs) (seen S hs)
    refine Finset.mem_biUnion.mpr ⟨t,tg,Finset.mem_union.mpr ?_⟩
    rcases ev with h|⟨p,pt,side,h⟩
    · exact .inl (Finset.mem_filter.mpr ⟨hs,h⟩)
    · refine .inr (Finset.mem_biUnion.mpr ⟨p,pt,Finset.mem_union.mpr ?_⟩)
      cases side
      · exact .inr (Finset.mem_filter.mpr ⟨hs,h⟩)
      · exact .inl (Finset.mem_filter.mpr ⟨hs,h⟩)
  apply (Finset.card_le_card sub).trans
  apply Finset.card_biUnion_le.trans
  apply Finset.sum_le_sum
  intro t ht
  apply (Finset.card_union_le ..).trans
  apply Nat.add_le_add
  · apply Finset.card_le_one.mpr
    intro S hs T ht'
    obtain ⟨s,a⟩ := Finset.mem_filter.mp hs
    obtain ⟨r,b⟩ := Finset.mem_filter.mp ht'
    by_contra ne
    exact unique_missing gap gp (Finset.mem_inter.mpr ⟨left S s,left T r⟩)
      (Finset.mem_inter.mpr ⟨right S s,right T r⟩) a b (pair S s T r ne)
  · apply Finset.card_biUnion_le.trans
    rw [Nat.mul_comm 2,←smul_eq_mul,←Finset.sum_const]
    apply Finset.sum_le_sum
    intro p hp
    have one (side) : (fail t p side).card≤1 := by
      apply Finset.card_le_one.mpr
      intro S hs T ht'
      obtain ⟨s,a⟩ := Finset.mem_filter.mp hs
      obtain ⟨r,b⟩ := Finset.mem_filter.mp ht'
      by_contra ne
      exact unique_break gap gp (Finset.mem_inter.mpr ⟨left S s,left T r⟩)
        (Nat.dvd_of_mem_divisors ht) (Nat.dvd_of_mem_primeFactors hp) a b (pair S s T r ne)
    exact (Finset.card_union_le ..).trans (Nat.add_le_add (one true) (one false))

/-- Only points shared by distinct members remain in the trace. Every
surviving point is joined to both anchors by an entire progression. -/
theorem trace_count {N g : ℕ} {A : Finset (Finset ℤ)} {x y : ℤ} {W : Finset ℤ}
    (legal : Legal (Ground N) A) (gap : y-x=(g:ℤ)) (gp : 0<g)
    (left : ∀ S∈A,x∈S∩W) (right : ∀ S∈A,y∈S∩W)
    (same : ∀ S∈A,∀ T∈A,S≠T → S∩T⊆W)
    (shared : ∀ S∈A,∀ z∈S∩W,∃ T∈A,S≠T ∧ z∈T) :
    (A.filter fun S => ¬IsAP (S∩W)).card≤min W.card (cost g 1 2) := by
  classical
  let C := A.filter fun S => ¬IsAP (S∩W)
  let D := C.image fun S => S∩W
  have sub : C⊆A := Finset.filter_subset _ _
  have pair (S) (hs : S∈C) (T) (ht : T∈C) (ne : S≠T) : IsAP ((S∩W)∩(T∩W)) := by
    have inc := same S (sub hs) T (sub ht) ne
    have eq : (S∩W)∩(T∩W)=S∩T := by
      ext t
      simp only [Finset.mem_inter]
      exact ⟨fun h => ⟨h.1.1,h.2.1⟩,fun h =>
        have hw := inc (Finset.mem_inter.mpr h)
        ⟨⟨h.1,hw⟩,h.2,hw⟩⟩
    rw [eq]
    exact legal.2 S (sub hs) T (sub ht) ne
  have card : D.card=C.card := by
    apply Finset.card_image_of_injOn
    intro S hs T ht eq
    by_contra ne
    have ap := pair S hs T ht ne
    change S∩W=T∩W at eq
    rw [←eq,Finset.inter_self] at ap
    exact (Finset.mem_filter.mp hs).2 ap
  have data (P) (hp : P∈D) : x∈P ∧ y∈P ∧ ¬IsAP P := by
    obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨left S (sub hs),right S (sub hs),(Finset.mem_filter.mp hs).2⟩
  change C.card≤_
  rw [←card]
  have law (P) (hp : P∈D) (Q) (hq : Q∈D) (ne : P≠Q) : IsAP (P∩Q) := by
    obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨T,ht,rfl⟩ := Finset.mem_image.mp hq
    exact pair S hs T ht (by rintro rfl; exact ne rfl)
  apply le_min
  · by_cases ne : D.Nonempty
    · have supp (P) (hp : P∈D) : P⊆W := by
        obtain ⟨S,_,rfl⟩ := Finset.mem_image.mp hp
        exact Finset.inter_subset_right
      have bound := AnchorCompletion38.actual_two_point_crooked_ground_capacity W D x y (by omega) ne
        ⟨supp,law⟩ (fun _ hs => (data _ hs).2.2) (fun _ hs => (data _ hs).1) (fun _ hs => (data _ hs).2.1)
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp ne]
  apply count_bad gap gp (fun S hs => (data S hs).1)
    (fun S hs => (data S hs).2.1) (fun S hs => (data S hs).2.2)
  · exact law
  intro P hp z hz
  obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨T,ht,ne,tz⟩ := shared S (sub hs) z hz
  have xy (i : ℤ) (h : ∀ U∈A,i∈U∩W) : i∈S∩T :=
    Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (h S (sub hs))).1,(Finset.mem_inter.mp (h T ht)).1⟩
  have hx := xy x left
  have hy := xy y right
  have hit := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1,tz⟩
  have inc : S∩T⊆S∩W := Finset.subset_inter Finset.inter_subset_left (same S (sub hs) T ht ne)
  obtain ⟨_,_,rep⟩ := actual_step (legal.2 S (sub hs) T ht ne)
  have div := apAt_dvd_sub rep hx hy
  rw [gap] at div
  exact ⟨Step (S∩T),⟨by exact_mod_cast div,fun w l u m => inc (fill rep hx hy w l u m)⟩,
    apAt_dvd_sub rep hx hit,fun w l u m => inc (fill rep hx hit w l u m)⟩

/-- Every site that belongs to only one member pays once. The exceptional
traces need at most one label per divisor and two per incident prime. -/
theorem pair_mass {N k : ℕ} {A : Finset (Finset ℤ)} {x y : ℤ}
    (legal : Legal (Ground N) A) (xy : x<y) (left : ∀ S∈A,x∈S) (right : ∀ S∈A,y∈S)
    (small : N≤5600) : (∑ S∈A,min k (Defect S))≤N+(k-1)*356 := by
  classical
  by_cases nonempty : A.Nonempty
  swap
  · simp [Finset.not_nonempty_iff_eq_empty.mp nonempty]
  obtain ⟨P,hP⟩ := nonempty
  have hx := (mem_ground N x).mp (legal.1 P hP (left P hP))
  have hy := (mem_ground N y).mp (legal.1 P hP (right P hP))
  let g := (y-x).toNat
  have gap : y-x=(g:ℤ) := by unfold g; omega
  have gp : 0<g := by omega
  by_cases two : 1<A.card
  swap
  · have h := Finset.sum_le_sum (s:=A) (fun S _ => min_le_left k (Defect S))
    rw [Finset.sum_const,smul_eq_mul] at h
    have t := Nat.mul_le_mul_right k (show A.card≤1 by omega)
    omega
  let W := (Ground N).filter fun z => ∃ S∈A,∃ T∈A,S≠T ∧ z∈S∩T
  have inside : W⊆Ground N := Finset.filter_subset _ _
  have same (S) (hs : S∈A) (T) (ht : T∈A) (ne : S≠T) : S∩T⊆W := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨legal.1 S hs (Finset.mem_inter.mp hz).1,S,hs,T,ht,ne,hz⟩
  have anchor (i : ℤ) (h : ∀ S∈A,i∈S) (S) (hs : S∈A) : i∈S∩W := by
    obtain ⟨T,ht,ne⟩ := Finset.exists_mem_ne two S
    exact Finset.mem_inter.mpr ⟨h S hs,same S hs T ht ne.symm (Finset.mem_inter.mpr ⟨h S hs,h T ht⟩)⟩
  have shared (S) (_ : S∈A) (z) (hz : z∈S∩W) : ∃ T∈A,S≠T ∧ z∈T := by
    obtain ⟨T,ht,U,hu,ne,h⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).2).2
    by_cases eq : S=T
    · exact ⟨U,hu,by rw [eq]; exact ne,(Finset.mem_inter.mp h).2⟩
    exact ⟨T,ht,eq,(Finset.mem_inter.mp h).1⟩
  have cap := trace_count legal gap gp (anchor x left) (anchor y right) same shared
  have disj : Set.Pairwise (↑A) (fun S T => Disjoint (S\W) (T\W)) := by
    intro S hs T ht ne
    apply Finset.disjoint_left.mpr
    intro z hS hT
    exact (Finset.mem_sdiff.mp hS).2 (same S hs T ht ne
      (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hS).1,(Finset.mem_sdiff.mp hT).1⟩))
  have outside : (∑ S∈A,(S\W).card)+W.card≤N := by
    have sub : A.biUnion (fun S => S\W)⊆Ground N\W := by
      intro z hz
      obtain ⟨S,hs,h⟩ := Finset.mem_biUnion.mp hz
      exact Finset.mem_sdiff.mpr ⟨legal.1 S hs (Finset.mem_sdiff.mp h).1,(Finset.mem_sdiff.mp h).2⟩
    rw [←Finset.card_biUnion disj]
    exact (Nat.add_le_add_right (Finset.card_le_card sub) _).trans_eq
      ((Finset.card_sdiff_add_card_eq_card inside).trans (ground_card N))
  have point (S) (_ : S∈A) :
      min k (Defect S)≤(S\W).card+(if ¬IsAP (S∩W) then k else 0) := by
    by_cases h : IsAP (S∩W)
    · have := AP_card_le_max h Finset.inter_subset_left
      have eq := Finset.card_sdiff_add_card_inter S W
      unfold Defect
      omega
    · rw [ite_eq_left h]; omega
  have cost := Finset.sum_le_sum point
  rw [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,smul_eq_mul] at cost
  have sites := le_trans cap (min_le_left _ _)
  have codes := le_trans (le_trans cap (min_le_right _ _)) (uniform gp (by omega))
  have bill := Nat.mul_le_mul_left (k-1) codes
  have pay := Nat.mul_le_mul_left (A.filter fun S => ¬IsAP (S∩W)).card (show k≤k-1+1 by omega)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm _ (k-1)] at pay
  omega

#print axioms pair_mass
end
end JSP233.EdgeWindow
