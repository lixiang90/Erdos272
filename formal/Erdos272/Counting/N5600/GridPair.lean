module

public import Erdos272.Counting.N5600.GridWidth
public import Erdos272.Resources.SourceBridge208
public import Erdos272.Core.AnchorCompletion38
public import Erdos272.Counting.N65968.FullSurplus65968
public import Erdos272.Global.N20258.FirstSparseCut20258

@[expose] public section
namespace JSP233.GridWindow
open WeightWindow (region covered)
open StarCompletion SourceBridge208 AnchorCompletion38 FirstSparseCut20258
open scoped Classical BigOperators
set_option autoImplicit false

/-- All traces keep the actual intersections. The crooked traces are therefore
distinct and themselves form a legal family on the smaller ground. -/
private theorem trace_count {N : ℕ} {A : Finset (Finset ℤ)} {x y : ℤ} {W : Finset ℤ}
    (legal : Legal (Ground N) A) (xy : x≠y) (left : ∀ S∈A,x∈S∩W) (right : ∀ S∈A,y∈S∩W)
    (same : ∀ S∈A,∀ T∈A,S≠T → S∩T⊆W) :
    (A.filter fun S => ¬IsAP (S∩W)).card≤W.card := by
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
  change C.card≤W.card
  rw [←card]
  by_cases ne : D.Nonempty
  · have data (P) (hp : P∈D) : P⊆W ∧ ¬IsAP P ∧ x∈P ∧ y∈P := by
      obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp hp
      exact ⟨Finset.inter_subset_right,(Finset.mem_filter.mp hs).2,left S (sub hs),right S (sub hs)⟩
    have law : Legal W D := by
      refine ⟨fun P hp => (data P hp).1,?_⟩
      intro P hp Q hq diff
      obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨T,ht,rfl⟩ := Finset.mem_image.mp hq
      exact pair S hs T ht (by rintro rfl; exact diff rfl)
    have cap := actual_two_point_crooked_ground_capacity W D x y xy ne law
      (fun P hp => (data P hp).2.1) (fun P hp => (data P hp).2.2.1) (fun P hp => (data P hp).2.2.2)
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

/-- Outside the region, each site belongs to at most one member. An AP trace
leaves at least the full defect outside the region. Only crooked traces pay k. -/
theorem pair_mass {N a k : ℕ} {A : Finset (Finset ℤ)} {x y : ℤ}
    (legal : Legal (Ground N) A) (xy : x<y) (left : ∀ S∈A,x∈S) (right : ∀ S∈A,y∈S)
    (small : N≤6000) (short : ∀ S∈A,MaxAPSize S≤a) :
    (∑ S∈A,min k (Defect S))≤N+(k-1)*width a := by
  classical
  by_cases nonempty : A.Nonempty
  swap
  · simp [Finset.not_nonempty_iff_eq_empty.mp nonempty]
  let W := Ground N ∩ region x y a
  have inside : W⊆Ground N := Finset.inter_subset_left
  have same (S) (hs : S∈A) (T) (ht : T∈A) (ne : S≠T) : S∩T⊆W := by
    intro z hz
    have ap := legal.2 S hs T ht ne
    exact Finset.mem_inter.mpr ⟨legal.1 S hs (Finset.mem_inter.mp hz).1,covered xy ap
      ((AP_card_le_max ap Finset.inter_subset_left).trans (short S hs))
      (Finset.mem_inter.mpr ⟨left S hs,left T ht⟩) (Finset.mem_inter.mpr ⟨right S hs,right T ht⟩) hz⟩
  have anchors (t : ℤ) (mem : ∀ S∈A,t∈S) (h : t=x ∨ t=y) (S) (hs : S∈A) : t∈S∩W :=
    by
      have sub : ({x,y}:Finset ℤ)⊆S := by
        intro u hu
        simp only [Finset.mem_insert,Finset.mem_singleton] at hu
        rcases hu with rfl|rfl
        · exact left S hs
        · exact right S hs
      have keep := (AP_card_le_max (pair_isAP x y) sub).trans (short S hs)
      exact Finset.mem_inter.mpr ⟨mem S hs,Finset.mem_inter.mpr ⟨legal.1 S hs (mem S hs),
        covered xy (pair_isAP x y) keep (by simp) (by simp) (by simpa using h)⟩⟩
  have cap := trace_count legal xy.ne (anchors x left (.inl rfl)) (anchors y right (.inr rfl)) same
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
  have wi : W.card≤width a := by
    obtain ⟨S,hs⟩ := nonempty
    have hx := (mem_ground N x).mp (legal.1 S hs (left S hs))
    have hy := (mem_ground N y).mp (legal.1 S hs (right S hs))
    exact region_cost xy (by omega) small a
  have bill : (k-1)*W.card≤(k-1)*width a := Nat.mul_le_mul_left _ wi
  have pay := Nat.mul_le_mul_left W.card (show k≤k-1+1 by omega)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm W.card (k-1)] at pay
  have bound := Nat.mul_le_mul_right k cap
  omega

#print axioms pair_mass
end JSP233.GridWindow
