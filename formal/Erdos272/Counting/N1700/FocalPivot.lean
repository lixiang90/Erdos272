module

public import Erdos272.Counting.N1700.FocalCover
public import Erdos272.Counting.N1700.FocalSparse

@[expose] public section
namespace JSP233.FocalWindow
open StarCompletion APGeometry APCount41 MarkedPairCount20258
open scoped Classical
set_option autoImplicit false

def width (s h : ℕ) := max s (min (2*s) h)

/-- Take the least right endpoint of the unions of large common-point
subfamilies. Every survivor has a site of reduced depth on that union. -/
theorem pivot {A : Finset (Finset ℤ)} {P : Finset ℤ → Finset ℤ} {n d s o k u : ℕ}
    (sub : ∀ S∈A,P S⊆Ground n) (nonempty : ∀ S∈A,(P S).Nonempty)
    (step : ∀ S∈A,∃ p,APAt (d:ℤ) p (P S)) (meet : ∀ S∈A,∀ T∈A,(S∩T).Nonempty)
    (size : ∀ S∈A,S.card≤s) (len : ∀ S∈A,(P S).card≤s) (few : ∀ S∈A,(S\P S).card≤k)
    (pair : ∀ t x,((A.filter (fun S => t∈P S)).filter (fun S => x∈S\P S)).card≤o)
    (outer : ∀ x,(A.filter (fun S => x∈S\P S)).card≤u) :
    ∃ t,(A.filter (fun S => t∉P S)).card≤2*(k*(width s ((n-1)/d+1)*o)+s*o)+k*u := by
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
    exact sparse nonempty step meet few (fun x => (depth x).trans sw)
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
  have low (x) (hx : x∈U) : (D x).card≤s*o := by
    by_contra! big
    obtain ⟨T,ht⟩ := Finset.card_pos.mp (show 0<(D x).card by omega)
    exact outside x big ⟨x,Finset.mem_inter.mpr ⟨hx,Finset.mem_biUnion.mpr
      ⟨T,ht,(Finset.mem_filter.mp ht).2⟩⟩⟩
  refine ⟨High U,sparse (A:=R) (fun S hs => nonempty S (inside hs)) (fun S hs => step S (inside hs))
    (fun S hs T ht => meet S (inside hs) T (inside ht)) (fun S hs => few S (inside hs)) ?_ ?_
    (fun x => (Finset.card_le_card (Finset.filter_subset_filter _ inside)).trans (outer x))⟩
  · intro x
    change (D x).card≤W*o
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
  · intro S hs
    obtain ⟨y,hy⟩ := touch S (inside hs)
    obtain ⟨ys,yu⟩ := Finset.mem_inter.mp hy
    by_cases yp : y∈P S
    · obtain ⟨p,hp⟩ := step S (inside hs)
      have neS := nonempty S (inside hs)
      have neU : U.Nonempty := ⟨z,hit⟩
      rcases le_total (High (P S)) (High U) with le|le
      · exact ⟨_,Finset.mem_insert_self ..,low _ (CoreCleanup208.same_step_intersection_high hp ap neS neU le
          ⟨y,Finset.mem_inter.mpr ⟨yp,yu⟩⟩)⟩
      · exact False.elim ((Finset.mem_filter.mp hs).2 (CoreCleanup208.same_step_intersection_high ap hp neU neS le
          ⟨y,Finset.mem_inter.mpr ⟨yu,yp⟩⟩))
    · exact ⟨y,Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨ys,yp⟩),low y yu⟩

#print axioms pivot
end JSP233.FocalWindow
