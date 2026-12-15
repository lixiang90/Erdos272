module

public import Erdos272.Certificates.N724.FlankThreshold

@[expose] public section
namespace JSP233.OutsideHit
open StarCompletion PrivatePairExistence
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1300000

/-- If more than N crooked members avoid c and have size at most b,
there are at most N+b² triples through c. A fixed small omitter meets
every triple. All but one of its points can be avoided a second time. -/
theorem triples {N b : ℕ} {c : ℤ} {F D R : Finset (Finset ℤ)}
    (law : Legal (Ground N) F) (sub : D⊆F) (many : N<D.card)
    (bad : ∀ S∈D, ¬IsAP S) (out : ∀ S∈D, c∉S) (size : ∀ S∈D, S.card≤b)
    (inc : R⊆F) (root : ∀ S∈R, c∈S) (three : ∀ S∈R, S.card=3) :
    R.card≤N+b*b := by
  classical
  have lawD : Legal (Ground N) D :=
    ⟨fun S hs => law.1 S (sub hs),fun S hs T ht => law.2 S (sub hs) T (sub ht)⟩
  have ne := Finset.card_pos.mp (show 0<D.card by omega)
  obtain ⟨T,ht⟩ := ne
  have meet {S U} (hs : S∈R) (hu : U∈D) : (S∩U).Nonempty :=
    isAP_nonempty (law.2 S (inc hs) U (sub hu) (by rintro rfl;exact out _ hu (root _ hs)))
  by_cases empty : R=∅
  · simp [empty]
  obtain ⟨A,ha⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  have pivot : ∃ p∈T,∀ x∈T,x≠p → ∃ U∈D,x∉U := by
    by_cases all : ∃ p∈T,∀ S∈D,p∈S
    · obtain ⟨p,hp,common⟩ := all
      refine ⟨p,hp,?_⟩
      intro x _ diff
      by_contra! other
      have cap := AnchorCompletion38.actual_two_point_crooked_ground_capacity (Ground N) D p x
        diff.symm (Finset.card_pos.mp (by omega)) lawD bad common other
      rw [ground_card] at cap
      omega
    push Not at all
    obtain ⟨p,hp⟩ := meet ha ht
    exact ⟨p,(Finset.mem_inter.mp hp).2,fun x hx _ => all x hx⟩
  obtain ⟨p,hp,pivot⟩ := pivot
  have witness (x : ℤ) (hx : x∈T.erase p) : ∃ U∈D,x∉U :=
    pivot _ (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1
  choose! U present miss using witness
  let options (x : ℤ) := (U x).image fun y => ({c,x,y} : Finset ℤ)
  let allP := (Ground N).image fun y => ({c,p,y} : Finset ℤ)
  have cover : R⊆allP ∪ (T.erase p).biUnion options := by
    intro S hs
    have sc := root S hs
    have name {x y : ℤ} (sx : x∈S) (sy : y∈S) (cx : c≠x) (cy : c≠y) (xy : x≠y) :
        ({c,x,y} : Finset ℤ)=S := by
      apply Finset.eq_of_subset_of_card_le
      · simp [Finset.insert_subset_iff,sc,sx,sy]
      · simp [three S hs,cx,cy,xy]
    by_cases sp : p∈S
    · have cp : c≠p := by rintro rfl; exact out _ ht hp
      have diff : ¬S⊆({c,p} : Finset ℤ) := by
        intro le
        have := Finset.card_le_card le
        simp [three S hs,cp] at this
      obtain ⟨y,sy,ny⟩ := Finset.not_subset.mp diff
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ny
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨y,law.1 S (inc hs) sy,name sp sy cp (Ne.symm ny.1) (Ne.symm ny.2)⟩)
    obtain ⟨x,hx⟩ := meet hs ht
    obtain ⟨sx,tx⟩ := Finset.mem_inter.mp hx
    have ex : x∈T.erase p := Finset.mem_erase.mpr ⟨by rintro rfl;exact sp sx,tx⟩
    obtain ⟨y,hy⟩ := meet hs (present x ex)
    obtain ⟨sy,uy⟩ := Finset.mem_inter.mp hy
    have cx : c≠x := fun eq => out _ ht (eq.symm ▸ tx)
    have cy : c≠y := fun eq => out _ (present x ex) (eq.symm ▸ uy)
    have xy : x≠y := fun eq => miss x ex (eq.symm ▸ uy)
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨x,ex,Finset.mem_image.mpr ⟨y,uy,name sx sy cx cy xy⟩⟩)
  apply (Finset.card_le_card cover).trans
  apply (Finset.card_union_le _ _).trans
  apply Nat.add_le_add (Finset.card_image_le.trans (ground_card N).le)
  apply Finset.card_biUnion_le.trans
  have paid := Finset.sum_le_sum (s:=T.erase p) (f:=fun x => (options x).card)
    (g:=fun _ => b) (fun x hx => Finset.card_image_le.trans (size _ (present x hx)))
  rw [Finset.sum_const,smul_eq_mul] at paid
  exact paid.trans (Nat.mul_le_mul_right _ ((Finset.card_erase_le ..).trans (size _ ht)))

#print axioms triples
end JSP233.OutsideHit
