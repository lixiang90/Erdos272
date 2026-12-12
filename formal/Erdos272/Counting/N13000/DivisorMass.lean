module

public import Erdos272.Counting.N13000.DivisorBudget
public import Erdos272.Resources.SourceBridge208
public import Erdos272.Core.AnchorCompletion38
public import Erdos272.Counting.N65968.FullSurplus65968
public import Erdos272.Global.N20258.FirstSparseCut20258

@[expose] public section
namespace JSP233.DivisorWindow
open StarCompletion SourceBridge208 AnchorCompletion38 FirstSparseCut20258
open scoped Classical BigOperators
set_option autoImplicit false

/-- Numerical bounds on the region size. The last number in each row
is the cost of the fifth most expensive column. -/
def caps : List (ℕ × ℕ × ℕ) :=
  [(25,460,47),(30,666,63),(35,853,99),(40,1081,121),
   (45,1312,163),(50,1624,191),(55,1866,215),(60,2198,269),
   (65,2512,321),(70,2817,357),(75,3132,381),(80,3587,452),
   (85,3989,488),(90,4383,532),(95,4802,662),(100,5315,714)]

def look (a : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 25410
  | r::rs => if a=r.1 then r.2.1 else look a rs

def width (a : ℕ) := look a caps

theorem region_cost {x y : ℤ} {N : ℕ} (xy : x<y)
    (gap : (y-x).toNat<N) (cap : N≤25410) (a : ℕ) :
    (Ground N ∩ region x y a).card ≤ width a := by
  have ok : caps.all (fun r => decide (r.1≤100 ∧ budget r.1 r.2.2≤r.2.1))=true := by
    decide +kernel
  unfold width
  generalize caps = cs at *
  induction cs with
  | nil =>
    simpa only [look,ground_card] using (Finset.card_le_card
      (Finset.inter_subset_left : Ground N ∩ region x y a ⊆ Ground N)).trans
        ((ground_card N).le.trans cap)
  | cons r rs ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [look]
    split
    · next ha =>
      subst a
      exact (Finset.card_le_card Finset.inter_subset_right).trans
        ((region_bound x y r.1).trans ((charged (by omega) (lt_of_lt_of_le gap cap) ok.1.1 r.2.2).trans ok.1.2))
    · exact ih ok.2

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
    (small : N≤25410) (short : ∀ S∈A,MaxAPSize S≤a) :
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

private theorem hits {N u v : ℕ} {F A : Finset (Finset ℤ)} {P : Finset ℤ}
    (legal : Legal (Ground N) F) (sub : A⊆F) (mem : P∈F) (ne : P.Nonempty)
    (len : P.card≤u) (f : Finset ℤ → ℕ)
    (point : ∀ x∈P,(∑ S∈A.filter (fun S => x∈S),f S)≤v) : (∑ S∈A,f S)≤u*v := by
  have total := FullSurplus65968.weighted_hits A id P f len point
  apply le_trans (le_of_eq (Finset.sum_congr rfl ?_)) total
  intro S hs
  have hit : (id S ∩ P).Nonempty := by
    by_cases eq : S=P
    · simpa [eq] using ne
    exact isAP_nonempty (legal.2 S (sub hs) P mem eq)
  rw [ite_eq_left hit]

theorem mass {N a k m r : ℕ} {A F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    (legal : Legal (Ground N) F) (cut : Cut N F m c T) (sub : A⊆F) (pos : 2≤m)
    (up : m≤r) (small : N≤25410) (short : ∀ S∈A,MaxAPSize S≤a) :
    (∑ S∈A,min k (Defect S))≤r*(r*(N+(k-1)*width a)) := by
  have mem := (Density41.actual_sparse_membership.mp cut.omitter).1
  apply hits legal sub mem (Finset.card_pos.mp (by rw [cut.size]; omega)) (cut.size.le.trans up)
  intro x hx
  obtain ⟨P,hp,miss,size⟩ := cut.crooked x (legal.1 T mem hx)
  have hit := (Finset.mem_filter.mp hp).1
  have pne : P.Nonempty := (isAP_nonempty (legal.2 P hit T mem (by rintro rfl; exact miss hx))).mono
    Finset.inter_subset_left
  apply hits legal ((Finset.filter_subset _ _).trans sub) hit pne (size.trans up)
  intro y hy
  let C := (A.filter fun S => x∈S).filter fun S => y∈S
  have within : C⊆A := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have localLaw : Legal (Ground N) C := ⟨fun S hs => legal.1 S (sub (within hs)),
    fun S hs U hu => legal.2 S (sub (within hs)) U (sub (within hu))⟩
  have left (S) (hs : S∈C) : x∈S := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
  have right (S) (hs : S∈C) : y∈S := (Finset.mem_filter.mp hs).2
  have core (S) (hs : S∈C) := short S (within hs)
  rcases lt_or_gt_of_ne (show x≠y by rintro rfl; exact miss hy) with h|h
  · exact pair_mass localLaw h left right small core
  · exact pair_mass localLaw h right left small core

#print axioms mass
end JSP233.DivisorWindow
