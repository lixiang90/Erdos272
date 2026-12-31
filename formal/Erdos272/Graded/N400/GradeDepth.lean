module

public import Erdos272.Graded.N400.GradeAverage
public import Erdos272.Graded.N400.GradeWing
public import Erdos272.Graded.N400.GradeSpacing

@[expose] public section
namespace JSP233.GradeContact
open SourceBridge208 FarCapacity112 StarCompletion APGeometry APCount41 MarkedPairCount20258
open VisibleWindow (touches)
open FocalWindow (cover)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- The least right endpoint of a dense block, as in VisibleWindow.pivot.
Keep its two depth bounds until the most frequent remaining mark is known.
The same lemma applies with the visible and the full line widths. -/
theorem pivot {A : Finset (Finset ℤ)} {P : Finset ℤ → Finset ℤ} {J : Finset ℤ} {n d s o k u a b D₀ B v W : ℕ}
    (legal : Legal (Ground n) A) (core : ∀ S∈A,MaximumAPCore S (P S))
    (sub : ∀ S∈A,P S⊆Ground n) (nonempty : ∀ S∈A,(P S).Nonempty)
    (step : ∀ S∈A,∃ p,APAt (d:ℤ) p (P S)) (meet : ∀ S∈A,∀ T∈A,(S∩T).Nonempty)
    (size : ∀ S∈A,(S\J).card≤s)
    (large : ∀ S∈A,a+1≤(P S).card) (len : ∀ S∈A,(P S).card≤b)
    (width : s≤W) (base : s*o=B+v) (full : W*o=D₀+v)
    (bound : ∀ U z, U⊆Ground n → APAt (d:ℤ) z U → z∈U → U.card≤min (breadth o a k b) ((n-1)/d+1) →
      (U\J).card≤W)
    (avoid : ∀ S∈A,∀ x∈S\P S,x∉J) (few : ∀ S∈A,(S\P S).card≤k)
    (pair : ∀ t x,((A.filter (fun S => t∈P S)).filter (fun S => x∈S\P S)).card≤o)
    (outer : ∀ x,(A.filter (fun S => x∈S\P S)).card≤u) :
    ∃ t,(A.filter (fun S => t∉P S)).card≤limit k B D₀ (reach n d a b k o) u+2*(k+1)*v := by
  classical
  have sw := Nat.mul_le_mul_right o width
  have residual {R : Finset (Finset ℤ)} (inc : R⊆A)
      (depth : ∀ t,(R.filter (fun S => t∈P S)).card≤W*o)
      (cheap : ∀ S∈R,∃ y∈insert (High (P S)) (S\P S),(R.filter (fun T => y∈P T)).card≤s*o) :
      R.card≤limit k B D₀ (reach n d a b k o) u+2*(k+1)*v := by
    obtain ⟨x,_,maximal⟩ := Finset.exists_max_image (insert 0 (R.biUnion id))
      (fun x => (fibre R P x).card) (Finset.insert_nonempty ..)
    have best (y) : (fibre R P y).card≤(fibre R P x).card := by
      rcases (fibre R P y).eq_empty_or_nonempty with e|⟨T,ht⟩
      · simp [e]
      obtain ⟨m,h⟩ := Finset.mem_filter.mp ht
      exact maximal y (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨T,m,(Finset.mem_sdiff.mp h).1⟩))
    have bound := (Finset.card_le_card (Finset.filter_subset_filter
      (fun S => x∈S\P S) inc)).trans (outer x)
    have meeting := fun S h T g => meet S (inc h) T (inc g)
    have lim := fun S h => few S (inc h)
    have old := FocalWindow.sparse (fun S h => nonempty S (inc h))
      (fun S h => step S (inc h)) meeting lim depth cheap best
    have hit := reached (A:=R) (P:=P) (o:=o)
      ⟨fun S h => legal.1 S (inc h),fun S h T g => legal.2 S (inc h) T (inc g)⟩
      (fun S h => core S (inc h))
      (fun S h => sub S (inc h)) (fun S h => step S (inc h))
      (fun S h => large S (inc h)) (fun S h => len S (inc h)) lim (fun y z =>
        (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset_filter _ inc))).trans
          (pair y z)) x
    have fresh := average meeting lim depth best x rfl hit
    have both := balanced meeting lim depth best x rfl hit
    rw [full,base] at old
    rw [full] at fresh both
    exact combine bound old fresh both
  let blocks := A.powerset.filter (fun C => s*o<C.card ∧ ∃ z,∀ S∈C,z∈P S)
  have info {C} (mem : C∈blocks) : C⊆A ∧ s*o<C.card ∧ ∃ z,∀ S∈C,z∈P S := by
    obtain ⟨inc,rest⟩ := Finset.mem_filter.mp mem
    exact ⟨Finset.mem_powerset.mp inc,rest⟩
  have block {D : Finset (Finset ℤ)} (inc : D⊆A) (big : s*o<D.card) {z} (all : ∀ S∈D,z∈P S) : D∈blocks :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr inc,big,z,all⟩
  rcases blocks.eq_empty_or_nonempty with empty|ne
  · have depth (x) : (A.filter (fun S => x∈P S)).card≤s*o := by
      by_contra! big
      have h := block (Finset.filter_subset _ _) big (z:=x) (fun S hs => (Finset.mem_filter.mp hs).2)
      simp [empty] at h
    refine ⟨0,(Finset.card_filter_le ..).trans ?_⟩
    exact residual (Finset.Subset.refl _) (fun t => (depth t).trans sw)
      (fun S _ => ⟨_,Finset.mem_insert_self ..,depth _⟩)
  obtain ⟨C,hC,least⟩ := Finset.exists_min_image blocks (fun D => High (D.biUnion P)) ne
  obtain ⟨sc,many,z,hz⟩ := info hC
  obtain ⟨E,e,plus,short,touch⟩ := contract legal core step meet size large len avoid few pair sc many hz
  obtain ⟨ap,hit,room⟩ := cover sub step len (e.trans sc) plus (fun S hs => hz S (e hs))
  have wide := le_min short (room.trans (min_le_right ..))
  let U := E.biUnion P
  have before : High U≤High (C.biUnion P) := by
    have g : High U∈C.biUnion P := by
      obtain ⟨S,s,h⟩ := Finset.mem_biUnion.mp (high_spec (show U.Nonempty from ⟨z,hit⟩)).1
      exact Finset.mem_biUnion.mpr ⟨S,e s,h⟩
    exact (high_spec ⟨_,g⟩).2 _ g
  let R := A.filter fun S => High U∉P S
  have inside : R⊆A := Finset.filter_subset _ _

  let D (x : ℤ) := R.filter (fun T => x∈P T)
  have inc (x) : D x⊆R := Finset.filter_subset _ _
  have outside (x) (big : s*o<(D x).card) : ¬(U∩(D x).biUnion P).Nonempty := by
    have sd := (inc x).trans inside
    have hx : ∀ S∈D x,x∈P S := fun _ hs => (Finset.mem_filter.mp hs).2
    obtain ⟨aq,q,_⟩ := cover sub step len sd (Finset.card_pos.mp (by omega)) hx
    intro meetU
    have h := CoreCleanup208.same_step_intersection_high ap aq ⟨z,hit⟩ ⟨x,q⟩
      (before.trans (least _ (block sd big hx))) meetU
    obtain ⟨S,hs,h⟩ := Finset.mem_biUnion.mp h
    exact (Finset.mem_filter.mp (inc x hs)).2 h
  have low (x) (hx : x∈U) : (D x).card≤s*o := by
    by_contra! big
    obtain ⟨T,ht⟩ := Finset.card_pos.mp (show 0<(D x).card by omega)
    exact outside x big ⟨x,Finset.mem_inter.mpr ⟨hx,Finset.mem_biUnion.mpr
      ⟨T,ht,(Finset.mem_filter.mp ht).2⟩⟩⟩
  refine ⟨High U,residual inside ?_ ?_⟩
  · intro x
    change (D x).card≤W*o
    by_cases big : s*o<(D x).card
    swap
    · exact (le_of_not_gt big).trans sw
    have card : (U\J).card≤W := bound U z (by
      intro w hw
      obtain ⟨S,hs,h⟩ := Finset.mem_biUnion.mp hw
      exact sub S (sc (e hs)) h) ap hit wide
    have bound := hits (D x) (U\J) (fun T => T\P T) (v:=o) (by
      intro y _
      apply (Finset.card_le_card ?_).trans (pair x y)
      exact Finset.filter_subset_filter _ (Finset.filter_subset_filter _ inside))
    apply (Finset.card_le_card ?_).trans (bound.trans (Nat.mul_le_mul_right o card))
    intro S hs
    obtain ⟨y,hy⟩ := touch S (inside (inc x hs))
    obtain ⟨ys,yu⟩ := Finset.mem_inter.mp hy
    have mark : y∈S\P S := Finset.mem_sdiff.mpr ⟨ys,
      fun h => outside x big ⟨y,Finset.mem_inter.mpr ⟨yu,Finset.mem_biUnion.mpr ⟨S,hs,h⟩⟩⟩⟩
    exact Finset.mem_filter.mpr ⟨hs,y,Finset.mem_inter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨yu,avoid S (inside (inc x hs)) y mark⟩,mark⟩⟩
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

end JSP233.GradeContact
