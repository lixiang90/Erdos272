module

public import Erdos272.Counting.N1700.FocalPivot

@[expose] public section
namespace JSP233.TwinBlocks
open StarCompletion APGeometry APCount41 MarkedPairCount20258
open scoped Classical
set_option autoImplicit false

open FocalWindow

/-- If the only mark of each member lies in a region avoided by all
cores, the least right endpoint covers all members except those carrying
the same mark as the member that realizes this endpoint. -/
private theorem one_side {A : Finset (Finset ℤ)} {P : Finset ℤ → Finset ℤ} {d : ℤ}
    {D u : ℕ} {U : Finset ℤ}
    (nonempty : ∀ S∈A,(P S).Nonempty) (step : ∀ S∈A,∃ p,APAt d p (P S))
    (meet : ∀ S∈A,∀ T∈A,(S∩T).Nonempty)
    (few : ∀ S∈A,(S\P S).card≤1) (paid : ∀ S∈A,(S∩U).Nonempty)
    (avoid : ∀ S∈A,¬(P S∩U).Nonempty)
    (depth : ∀ x,(A.filter (fun S => x∈P S)).card≤D)
    (outer : ∀ x,(A.filter (fun S => x∈S\P S)).card≤u) : A.card≤D+u := by
  classical
  rcases A.eq_empty_or_nonempty with h|ne
  · simp [h]
  have mark (S) (hs : S∈A) : ∃ x∈U,S\P S={x} := by
    obtain ⟨x,hx⟩ := paid S hs
    obtain ⟨xs,xu⟩ := Finset.mem_inter.mp hx
    have m : x∈S\P S := Finset.mem_sdiff.mpr ⟨xs,fun h => avoid S hs ⟨x,Finset.mem_inter.mpr ⟨h,xu⟩⟩⟩
    refine ⟨x,xu,Finset.Subset.antisymm (fun y hy => ?_) (Finset.singleton_subset_iff.mpr m)⟩
    exact Finset.mem_singleton.mpr (Finset.card_le_one.mp (few S hs) _ hy _ m)
  obtain ⟨S,hs,lo⟩ := Finset.exists_min_image A (fun T => High (P T)) ne
  obtain ⟨p,ap⟩ := step S hs
  obtain ⟨x,xu,xs⟩ := mark S hs
  apply (Finset.card_le_card ?_).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add (depth (High (P S))) (outer x)))
  intro T ht
  obtain ⟨y,hy⟩ := meet S hs T ht
  obtain ⟨ys,yt⟩ := Finset.mem_inter.mp hy
  by_cases yu : y∈U
  · have my : y∈S\P S := Finset.mem_sdiff.mpr ⟨ys,fun h => avoid S hs ⟨y,Finset.mem_inter.mpr ⟨h,yu⟩⟩⟩
    rw [xs,Finset.mem_singleton] at my
    subst y
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht,Finset.mem_sdiff.mpr
      ⟨yt,fun h => avoid T ht ⟨_,Finset.mem_inter.mpr ⟨h,xu⟩⟩⟩⟩)
  have core (V) (hv : V∈A) (mem : y∈V) : y∈P V := by
    obtain ⟨z,hz,e⟩ := mark V hv
    by_contra h
    have i : y∈V\P V := Finset.mem_sdiff.mpr ⟨mem,h⟩
    rw [e,Finset.mem_singleton] at i
    exact yu (i.symm ▸ hz)
  obtain ⟨q,aq⟩ := step T ht
  exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht,
    CoreCleanup208.same_step_intersection_high ap aq (nonempty S hs) (nonempty T ht)
      (lo T ht) ⟨_,Finset.mem_inter.mpr ⟨core S hs ys,core T ht yt⟩⟩⟩)

/-- Choose the first large block by its last site. A second large block
forces a partition according to which of the two disjoint regions the
core meets. In each part all marks are on the opposite region. -/
theorem pivot {A : Finset (Finset ℤ)} {P : Finset ℤ → Finset ℤ} {n d s o u : ℕ}
    (sub : ∀ S∈A,P S⊆Ground n) (nonempty : ∀ S∈A,(P S).Nonempty)
    (step : ∀ S∈A,∃ p,APAt (d:ℤ) p (P S)) (meet : ∀ S∈A,∀ T∈A,(S∩T).Nonempty)
    (size : ∀ S∈A,S.card≤s) (len : ∀ S∈A,(P S).card≤s) (few : ∀ S∈A,(S\P S).card≤1)
    (pair : ∀ t x,((A.filter (fun S => t∈P S)).filter (fun S => x∈S\P S)).card≤o)
    (outer : ∀ x,(A.filter (fun S => x∈S\P S)).card≤u)
    (cheap : u≤s*o) :
    ∃ t,(A.filter (fun S => t∉P S)).card≤2*(1*(s*o)+s*o)+1*u := by
  classical
  let blocks := A.powerset.filter (fun C => s*o<C.card ∧ ∃ z,∀ S∈C,z∈P S)
  have info {C} (mem : C∈blocks) : C⊆A ∧ s*o<C.card ∧ ∃ z,∀ S∈C,z∈P S := by
    obtain ⟨inc,rest⟩ := Finset.mem_filter.mp mem
    exact ⟨Finset.mem_powerset.mp inc,rest⟩
  have block {D : Finset (Finset ℤ)} (inc : D⊆A) (big : s*o<D.card) {z} (all : ∀ S∈D,z∈P S) : D∈blocks :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr inc,big,z,all⟩
  let W := width s ((n-1)/d+1)
  have sw : s*o≤W*o := Nat.mul_le_mul_right o (le_max_left ..)
  rcases blocks.eq_empty_or_nonempty with empty|ne
  · have depth (x) : (A.filter (fun S => x∈P S)).card≤s*o := by
      by_contra! big
      have h := block (Finset.filter_subset _ _) big (z:=x) (fun S hs => (Finset.mem_filter.mp hs).2)
      simp [empty] at h
    refine ⟨0,(Finset.card_filter_le ..).trans ?_⟩
    exact sparse nonempty step meet few depth
      (fun S _ => ⟨_,Finset.mem_insert_self ..,depth _⟩) outer
  obtain ⟨C,hC,least⟩ := Finset.exists_min_image blocks (fun D => High (D.biUnion P)) ne
  obtain ⟨sc,many,z,hz⟩ := info hC
  obtain ⟨ap,hit,card⟩ := cover sub step len sc (Finset.card_pos.mp (by omega)) hz
  let U := C.biUnion P
  let R := A.filter fun S => High U∉P S
  have inside : R⊆A := Finset.filter_subset _ _
  have touch := touches meet size pair sc many hz
  let D (x : ℤ) := R.filter (fun T => x∈P T)
  have inc (x) : D x⊆R := Finset.filter_subset _ _
  have outside (x) (big : s*o<(D x).card) : ¬(U∩(D x).biUnion P).Nonempty := by
    have sd := (inc x).trans inside
    have hx : ∀ S∈D x,x∈P S := fun _ hs => (Finset.mem_filter.mp hs).2
    obtain ⟨aq,q,_⟩ := cover sub step len sd (Finset.card_pos.mp (by omega)) hx
    intro meetU
    have h := CoreCleanup208.same_step_intersection_high ap aq ⟨z,hit⟩ ⟨x,q⟩
      (least _ (block sd big hx)) meetU
    obtain ⟨S,hs,h⟩ := Finset.mem_biUnion.mp h
    exact (Finset.mem_filter.mp (inc x hs)).2 h
  have allDepth (x) : (D x).card≤W*o := by
    by_cases big : s*o<(D x).card
    swap
    · exact (le_of_not_gt big).trans sw
    have bound := hits (D x) U (fun T => T\P T) (v:=o) (by
      intro y _
      apply (Finset.card_le_card ?_).trans (pair x y)
      exact Finset.filter_subset_filter _ (Finset.filter_subset_filter _ inside))
    apply (Finset.card_le_card ?_).trans (bound.trans (Nat.mul_le_mul_right o (card.trans (le_max_right ..))))
    intro S hs
    obtain ⟨y,hy⟩ := touch S (inside (inc x hs))
    obtain ⟨ys,yu⟩ := Finset.mem_inter.mp hy
    exact Finset.mem_filter.mpr ⟨hs,y,Finset.mem_inter.mpr ⟨yu,Finset.mem_sdiff.mpr ⟨ys,
      fun h => outside x big ⟨y,Finset.mem_inter.mpr ⟨yu,Finset.mem_biUnion.mpr ⟨S,hs,h⟩⟩⟩⟩⟩⟩
  by_cases lowDepth : ∀ x,(D x).card≤s*o
  · exact ⟨High U,sparse (A:=R) (fun S hs => nonempty S (inside hs)) (fun S hs => step S (inside hs))
      (fun S hs T ht => meet S (inside hs) T (inside ht)) (fun S hs => few S (inside hs))
      lowDepth (fun _ _ => ⟨_,Finset.mem_insert_self ..,lowDepth _⟩)
      (fun x => (Finset.card_le_card (Finset.filter_subset_filter _ inside)).trans (outer x))⟩
  obtain ⟨x,hx⟩ := not_forall.mp lowDepth
  have big := lt_of_not_ge hx
  let V := (D x).biUnion P
  have sd := (inc x).trans inside
  have commonX : ∀ S∈D x,x∈P S := fun _ hs => (Finset.mem_filter.mp hs).2
  obtain ⟨aq,q,_⟩ := cover sub step len sd (Finset.card_pos.mp (by omega)) commonX
  have touchesV := touches meet size pair sd big commonX
  have order : High U≤High V := least _ (block sd big commonX)
  let G := R.filter (fun S => (P S∩U).Nonempty)
  let H := R.filter (fun S => ¬(P S∩U).Nonempty)
  have gi : G⊆R := Finset.filter_subset _ _
  have hi : H⊆R := Finset.filter_subset _ _
  have total : G.card+H.card=R.card := Finset.card_filter_add_card_filter_not (s:=R) _
  have first : G.card≤s*o+u := by
    refine one_side (A:=G) (fun S hs => nonempty S (inside (gi hs))) (fun S hs => step S (inside (gi hs)))
      (fun S hs T ht => meet S (inside (gi hs)) T (inside (gi ht))) (fun S hs => few S (inside (gi hs)))
      (U:=V) (fun S hs => touchesV S (inside (gi hs))) ?_ ?_
      (fun y => (Finset.card_le_card (Finset.filter_subset_filter _ (gi.trans inside))).trans (outer y))
    · intro S hs meetV
      obtain ⟨p,hp⟩ := step S (inside (gi hs))
      have n := nonempty S (inside (gi hs))
      have meetU := (Finset.mem_filter.mp hs).2
      have lower : High U≤High (P S) := by
        by_contra! lt
        have m := CoreCleanup208.same_step_intersection_high hp aq n ⟨x,q⟩ (lt.le.trans order) meetV
        have a := CoreCleanup208.same_step_intersection_high hp ap n ⟨z,hit⟩ lt.le meetU
        exact outside x big ⟨_,Finset.mem_inter.mpr ⟨a,m⟩⟩
      exact (Finset.mem_filter.mp (gi hs)).2
        (CoreCleanup208.same_step_intersection_high ap hp ⟨z,hit⟩ n lower (by rwa [Finset.inter_comm]))
    intro y
    by_contra! large
    have manyY : s*o<(D y).card :=
      lt_of_lt_of_le large (Finset.card_le_card (Finset.filter_subset_filter _ gi))
    obtain ⟨S,hs⟩ := Finset.card_pos.mp (show 0<(G.filter (fun S => y∈P S)).card by omega)
    obtain ⟨mem,ys⟩ := Finset.mem_filter.mp hs
    obtain ⟨i,ih⟩ := (Finset.mem_filter.mp mem).2
    obtain ⟨ip,iu⟩ := Finset.mem_inter.mp ih
    exact outside y manyY ⟨i,Finset.mem_inter.mpr ⟨iu,Finset.mem_biUnion.mpr
      ⟨S,Finset.mem_filter.mpr ⟨gi mem,ys⟩,ip⟩⟩⟩
  have second : H.card≤W*o+u :=
    one_side (A:=H) (fun S hs => nonempty S (inside (hi hs))) (fun S hs => step S (inside (hi hs)))
      (fun S hs T ht => meet S (inside (hi hs)) T (inside (hi ht))) (fun S hs => few S (inside (hi hs)))
      (U:=U) (fun S hs => touch S (inside (hi hs))) (fun _ hs => (Finset.mem_filter.mp hs).2)
      (fun y => (Finset.card_le_card (Finset.filter_subset_filter _ hi)).trans (allDepth y))
      (fun y => (Finset.card_le_card (Finset.filter_subset_filter _ (hi.trans inside))).trans (outer y))
  have w : W*o≤2*(s*o) := by
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right o (show W≤2*s by unfold W width; omega)
  refine ⟨High U,?_⟩
  change R.card≤2*(1*(s*o)+s*o)+1*u
  omega

#print axioms pivot
end JSP233.TwinBlocks
