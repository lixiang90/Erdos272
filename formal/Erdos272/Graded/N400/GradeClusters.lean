module

public import Erdos272.Graded.N400.GradeRows
public import Erdos272.Graded.N400.GradeBlock
public import Erdos272.Core.N65172.APCoatom65172

@[expose] public section
namespace JSP233.GradeBlock
open StarCompletion GradeWindow GradeMass GradePacking
open FirstSparseCut20258 PrivatePairExistence SourceBridge208 Density41 SparseSmall39
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000

variable {N m s d : ℕ} {F A : Finset (Finset ℤ)} {c x y : ℤ} {P Q T J K : Finset ℤ}

def Repeated (A : Finset (Finset ℤ)) (m : ℕ) (P : Finset ℤ) :=
  ∃ Q∈A,(P∩Q).card=m-1

def Core (N w m : ℕ) (F : Finset (Finset ℤ)) (J : Finset ℤ) :=
  J.card=m-1 ∧ IsAP J ∧ Cover N F J (rows w 1 1)

def Close (N m : ℕ) (F : Finset (Finset ℤ)) (w : ℕ := N) :=
  ∀ J K, Core N w m F J → Core N w m F K → (J∩K).Nonempty → m-2≤(J∩K).card

theorem core {w : ℕ} (rate : Price N m w) (law : Legal (Ground N) F) (lo : 5≤m) (mn : m≤N)
    (hp : P∈F) (hq : Q∈F) (ps : P.card=m) (qs : Q.card=m)
    (e : (P∩Q).card=m-1) : Core N w m F (P∩Q) :=
  ⟨e,law.2 _ hp _ hq (by rintro rfl; rw [Finset.inter_self] at e; omega),
    shared_at rate (by omega) law hp hq (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
      (by omega) (by omega) (by omega)⟩

/-- At a fixed extra point x the remaining cores are disjoint. If they
shared m-2 points, one member would have two different AP coatoms. -/
private theorem disjoint {w : ℕ} (law : Legal (Ground N) F) (sub : A⊆CrookedMembers F)
    (lo : 5≤m) (size : ∀ V∈A,V.card=m) (close : Close N m F w)
    (row : ∀ V∈A,x∈V ∧ Core N w m F (V.erase x)) :
    (↑A : Set (Finset ℤ)).PairwiseDisjoint (fun V => V.erase x) := by
  let f := fun V : Finset ℤ => V.erase x
  have inc : A⊆F := sub.trans (Finset.filter_subset _ _)
  intro V hv W hw ne
  obtain ⟨v,a⟩ := row V hv
  obtain ⟨w,b⟩ := row W hw
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  have e := close _ _ a b ⟨z,Finset.mem_inter.mpr ⟨hz,hz'⟩⟩
  have xmem := Finset.mem_inter.mpr ⟨v,w⟩
  rw [show V.erase x∩W.erase x=(V∩W).erase x by ext; simp; tauto,
    Finset.card_erase_of_mem xmem] at e
  have lt := Finset.card_lt_card (show V∩W ⊂ V from
    ⟨Finset.inter_subset_left,fun h => ne (Finset.eq_of_subset_of_card_le
      (h.trans Finset.inter_subset_right) (by rw [size V hv,size W hw]))⟩)
  have eq := APCoatom65172.unique_AP_coatom (m:=m-1) (by omega)
    (show V.card=m-1+1 by rw [size V hv]; omega) (Finset.mem_filter.mp (sub hv)).2
    (Finset.erase_subset x V) (Finset.inter_subset_left (s₂:=W)) a.1
    (by rw [size V hv] at lt; omega) a.2.1 (law.2 _ (inc hv) _ (inc hw) ne)
  exact (Finset.mem_erase.mp (eq.symm ▸ xmem : x∈V.erase x)).1 rfl

/-- A repeated core cannot meet two disjoint repeated cores. -/
private theorem unique {w : ℕ} (lo : 5≤m) (close : Close N m F w)
    {L : Finset ℤ} (i : Core N w m F J) (j : Core N w m F K) (k : Core N w m F L)
    (d : Disjoint K L) (p : (J∩K).Nonempty) (q : (J∩L).Nonempty) : False := by
  have eq := Finset.card_union_of_disjoint
    (show Disjoint (J∩K) (J∩L) from d.mono Finset.inter_subset_right Finset.inter_subset_right)
  have cap := Finset.card_le_card
    (Finset.union_subset (Finset.inter_subset_left (s₁:=J) (s₂:=K))
      (Finset.inter_subset_left (s₂:=L)))
  have := close _ _ i j p
  have := close _ _ i k q
  rw [eq,i.1] at cap
  omega

/-- Index a repeated core by the one point outside it. If x indexes
two disjoint cores, any other row outside their union has to use x.
A row in their union can also meet the opposite core once. -/
theorem clusters_at {w : ℕ} (rate : Price N m w) (law : Legal (Ground N) F)
    (lo : 5≤m) (mn : m≤N)
    (sub : A⊆CrookedMembers F) (size : ∀ V∈A,V.card=m) (close : Close N m F w) :
    (A.filter (Repeated A m)).card≤N+2*m+N/(m-1) := by
  let H := fun x => A.filter fun V => x∈V ∧ Core N w m F (V.erase x)
  have i (x) : H x⊆A := Finset.filter_subset _ _
  have inc : A⊆F := sub.trans (Finset.filter_subset _ _)
  have row (x) (S) (hs : S∈H x) := (Finset.mem_filter.mp hs).2
  have dis (x) := disjoint law ((i x).trans sub) lo (fun V h => size _ (i x h)) close (row x)
  have all : A.filter (Repeated A m)⊆(Ground N).biUnion H := by
    intro V hv
    obtain ⟨h,W,u,eq⟩ := Finset.mem_filter.mp hv
    have cls := core rate law lo mn (inc h) (inc u) (size V h) (size W u) eq
    have miss : (V\(V∩W)).card=1 := by
      rw [Finset.card_sdiff_of_subset Finset.inter_subset_left,size V h,eq]; omega
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0<(V\(V∩W)).card by omega)
    obtain ⟨zv,no⟩ := Finset.mem_sdiff.mp hz
    have iden : V∩W=V.erase z := Finset.eq_of_subset_of_card_le
      (fun y hy => Finset.mem_erase.mpr ⟨by rintro rfl; exact no hy,(Finset.mem_inter.mp hy).1⟩)
      (by rw [Finset.card_erase_of_mem zv,size V h,eq])
    exact Finset.mem_biUnion.mpr ⟨z,law.1 V (inc h) zv,Finset.mem_filter.mpr ⟨h,zv,iden ▸ cls⟩⟩
  refine ((Finset.card_le_card all).trans Finset.card_biUnion_le).trans ?_
  have npos := Nat.zero_le (N/(m-1))
  by_cases small : ∀ x∈Ground N,(H x).card≤1
  · have := Finset.sum_le_sum small
    rw [Finset.sum_const,smul_eq_mul,ground_card] at this
    omega
  push Not at small
  obtain ⟨x,hx,big⟩ := small
  obtain ⟨S,hs,T,ht,ne⟩ := Finset.one_lt_card.mp big
  have dx : Disjoint (S.erase x) (T.erase x) := dis x hs ht ne
  have bound : (H x).card≤N/(m-1) := by
    have u : (H x).biUnion (fun V => V.erase x)⊆Ground N := Finset.biUnion_subset.mpr
      fun V hv => (Finset.erase_subset ..).trans (law.1 V (inc (i x hv)))
    have card := Finset.card_le_card u
    rw [Finset.card_biUnion (dis x),ground_card,Finset.sum_congr rfl
      (show ∀ V∈H x,(V.erase x).card=m-1 from fun V h => (row x V h).2.1),
      Finset.sum_const,smul_eq_mul] at card
    exact (Nat.le_div_iff_mul_le (by omega : 0<m-1)).mpr card
  have price (y) (_ : y∈Ground N) :
      (H y).card≤1+(if y∈S∪T then 1 else 0)+(if y=x then N/(m-1) else 0) := by
    by_cases eq : y=x
    · subst y; rw [ite_eq_left rfl]; omega
    let D := (H y).filter fun V => x∉V.erase y
    have touch (V) (hv : V∈D) {R} (hr : R∈H x) (out : y∉R) :
        (V.erase y∩R.erase x).Nonempty := by
      obtain ⟨v,miss⟩ := Finset.mem_filter.mp hv
      have r := i x hr
      obtain ⟨z,hz⟩ := meets_of_mem law (inc r)
        (Finset.card_pos.mp (by rw [size R r]; omega)) V (inc (i y v))
      obtain ⟨zv,zr⟩ := Finset.mem_inter.mp hz
      have mem := Finset.mem_erase.mpr (show z≠y ∧ z∈V from ⟨by rintro rfl; contradiction,zv⟩)
      exact ⟨z,Finset.mem_inter.mpr ⟨mem,Finset.mem_erase.mpr ⟨by rintro rfl; contradiction,zr⟩⟩⟩
    have atX : ((H y).filter fun V => x∈V.erase y).card≤1 := by
      apply Finset.card_le_one.mpr
      intro U h V g
      obtain ⟨a,b⟩ := Finset.mem_filter.mp h
      obtain ⟨c,d⟩ := Finset.mem_filter.mp g
      exact Classical.byContradiction fun n => Finset.disjoint_left.mp (dis y a c n) b d
    have count : ((H y).filter fun V => x∈V.erase y).card+D.card=(H y).card :=
      Finset.card_filter_add_card_filter_not (s:=H y) _
    by_cases e : y∈S∪T
    · obtain ⟨R,r,no⟩ : ∃ R∈H x,y∉R := by
        by_cases b : y∈S
        · exact ⟨T,ht,fun c => Finset.disjoint_left.mp dx (Finset.mem_erase.mpr ⟨eq,b⟩)
            (Finset.mem_erase.mpr ⟨eq,c⟩)⟩
        exact ⟨S,hs,b⟩
      have card : D.card≤1 := by
        apply Finset.card_le_one.mpr
        intro V h W g
        have v := (Finset.mem_filter.mp h).1
        have u := (Finset.mem_filter.mp g).1
        by_contra diff
        exact unique lo close (row x R r).2 (row y V v).2 (row y W u).2 (dis y v u diff)
          (by rw [Finset.inter_comm]; exact touch V h r no)
          (by rw [Finset.inter_comm]; exact touch W g r no)
      rw [ite_eq_left e]; omega
    have empty : D=∅ := Finset.eq_empty_of_forall_notMem fun V h =>
      unique lo close (row y V (Finset.mem_filter.mp h).1).2 (row x S hs).2 (row x T ht).2 dx
        (touch V h hs fun p => e (Finset.mem_union_left _ p))
        (touch V h ht fun p => e (Finset.mem_union_right _ p))
    rw [empty,Finset.card_empty] at count
    omega
  have total := Finset.sum_le_sum price
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,ground_card,
    Finset.sum_ite_eq',ite_eq_left hx,←Finset.sum_filter,Finset.sum_const,smul_eq_mul] at total
  have cap : ((Ground N).filter fun y => y∈S∪T).card≤2*m := by
    refine (Finset.card_le_card (show _⊆S∪T from fun _ h => (Finset.mem_filter.mp h).2)).trans
      ((Finset.card_union_le ..).trans ?_)
    rw [size S (i x hs),size T (i x ht),two_mul]
  omega

theorem clusters (hi : N≤720) (law : Legal (Ground N) F) (lo : 5≤m) (mn : m≤N)
    (sub : A⊆CrookedMembers F) (size : ∀ V∈A,V.card=m) (close : Close N m F) :
    (A.filter (Repeated A m)).card≤5*N :=
  (clusters_at (Price.usual hi) law lo mn sub size close).trans
    (by have := Nat.div_le_self N (m-1); omega)

end JSP233.GradeBlock
