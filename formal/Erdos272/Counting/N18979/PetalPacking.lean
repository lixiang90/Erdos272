module

public import Erdos272.Counting.N20258.TwoTransversals20258

@[expose] public section
namespace JSP233.PetalPacking
open StarCompletion PrivatePairExistence AnchorCompletion38
open scoped Classical BigOperators
set_option autoImplicit false

abbrev sites (c : ℤ) (G : Finset (Finset ℤ)) := G.biUnion (fun S => S.erase c)

/-- A common second point charges its crooked family to the sites actually used. -/
private theorem point {Ω : Finset ℤ} {F C : Finset (Finset ℤ)} {c x : ℤ}
    (legal : Legal Ω F) (sub : C ⊆ CrookedMembers F) (root : ∀ S ∈ C, c ∈ S) (xc : x ≠ c) :
    (C.filter (fun S => x ∈ S)).card ≤ (sites c C).card := by
  classical
  let A := C.filter (fun S => x ∈ S)
  change A.card ≤ _
  by_cases ne : A.Nonempty
  · have mem {S} (hS : S∈A) := (Finset.mem_filter.mp hS).1
    have localLegal : Legal (insert c (sites c C)) A := by
      refine ⟨?_, fun S hs T ht => legal.2 S (Finset.mem_filter.mp (sub (mem hs))).1
        T (Finset.mem_filter.mp (sub (mem ht))).1⟩
      intro S hs y hy
      by_cases eq : y=c
      · simp [eq]
      · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨S,mem hs,Finset.mem_erase.mpr ⟨eq,hy⟩⟩)
    have cap := actual_two_point_crooked_ground_capacity _ A c x xc.symm ne localLegal
      (fun S hs => (Finset.mem_filter.mp (sub (mem hs))).2)
      (fun S hs => root S (mem hs)) (fun _ hs => (Finset.mem_filter.mp hs).2)
    have size := Finset.card_insert_le c (sites c C)
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

/-- Subsets of a petal with more than half its sites must meet. -/
private theorem bridge {P S T : Finset ℤ} {k : ℕ}
    (left : k ≤ (P ∩ S).card) (right : k ≤ (S ∩ T).card) (size : S.card < 2*k) :
    (P ∩ T).Nonempty := by
  by_contra no
  have dis : Disjoint (P ∩ S) (S ∩ T) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have meet : (P ∩ T).Nonempty := ⟨x,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,(Finset.mem_inter.mp hy).2⟩⟩
    exact no meet
  have bound := Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_left :
    (P ∩ S) ∪ (S ∩ T) ⊆ S)
  rw [Finset.card_union_of_disjoint dis] at bound
  omega

/-- If two petals either are disjoint or share a strict majority of the maximum
petal size, each connected class pays for itself on its own support. -/
theorem bound {Ω : Finset ℤ} {F G : Finset (Finset ℤ)} {c : ℤ} {k : ℕ}
    (legal : Legal Ω F) (sub : G ⊆ CrookedMembers F) (pos : 0<k)
    (root : ∀ S ∈ G, c ∈ S) (nonempty : ∀ S ∈ G, (S.erase c).Nonempty)
    (small : ∀ S ∈ G, (S.erase c).card < 2*k)
    (gap : ∀ S ∈ G, ∀ T ∈ G, (S.erase c ∩ T.erase c).Nonempty → k ≤ (S.erase c ∩ T.erase c).card) :
    G.card ≤ 2*(sites c G).card := by
  classical
  suffices aux : ∀ A ⊆ G, A.card ≤ 2*(sites c A).card from aux G (Finset.Subset.refl _)
  intro A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro aG
    by_cases empty : A = ∅
    · simp [empty]
    obtain ⟨P,hP⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    let hits := fun S : Finset ℤ => (P.erase c ∩ S.erase c).Nonempty
    let C := A.filter hits
    let D := A.filter (fun S => ¬ hits S)
    have pin : hits P := by simpa only [hits,Finset.inter_self] using nonempty P (aG hP)
    have dA : D ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,fun eq =>
      (Finset.mem_filter.mp (eq ▸ hP : P∈D)).2 pin⟩
    have rest := ih D dA (dA.subset.trans aG)
    have cG : C ⊆ G := (Finset.filter_subset _ _).trans aG
    have each (S : Finset ℤ) (hs : S ∈ C) : k ≤ (P.erase c ∩ S.erase c).card :=
      gap P (aG hP) S (cG hs) (Finset.mem_filter.mp hs).2
    have incidence : C.card*k ≤ (P.erase c).card*(sites c C).card := calc
      _ = ∑ _S∈C,k := by simp
      _ ≤ ∑ S∈C,(P.erase c ∩ S.erase c).card := Finset.sum_le_sum each
      _ = ∑ x∈P.erase c,(C.filter (fun S => x∈S)).card := by
        have one (S : Finset ℤ) : (P.erase c ∩ S.erase c).card =
            ∑ x∈P.erase c, if x∈S then 1 else 0 := by
          rw [Finset.sum_boole]
          congr 1
          ext x
          simp only [Finset.mem_inter,Finset.mem_erase,Finset.mem_filter]
          tauto
        simp_rw [one]
        rw [Finset.sum_comm]
        simp
      _ ≤ ∑ _x∈P.erase c,(sites c C).card := Finset.sum_le_sum (fun x hx =>
        point legal (cG.trans sub) (fun S hs => root S (cG hs)) (Finset.mem_erase.mp hx).1)
      _ = _ := by simp
    have group : C.card ≤ 2*(sites c C).card := by
      apply Nat.le_of_mul_le_mul_right _ pos
      calc
        _ ≤ _ := incidence
        _ ≤ (2*k)*(sites c C).card := Nat.mul_le_mul_right _ (small P (aG hP)).le
        _ = _ := by ring
    have dis : Disjoint (sites c C) (sites c D) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨S,hs,xs⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨T,ht,xt⟩ := Finset.mem_biUnion.mp hy
      have st := gap S (cG hs) T (aG (dA.subset ht)) ⟨x,Finset.mem_inter.mpr ⟨xs,xt⟩⟩
      exact (Finset.mem_filter.mp ht).2 (bridge (each S hs) st (small S (cG hs)))
    have unionSub : sites c C ∪ sites c D ⊆ sites c A := Finset.union_subset
      (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.filter_subset _ _))
      (Finset.biUnion_subset_biUnion_of_subset_left _ dA.subset)
    have support := Finset.card_le_card unionSub
    rw [Finset.card_union_of_disjoint dis] at support
    have split : C.card+D.card=A.card := Finset.card_filter_add_card_filter_not (s:=A) hits
    omega

end JSP233.PetalPacking
