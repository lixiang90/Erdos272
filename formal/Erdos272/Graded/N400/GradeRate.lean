module

public import Erdos272.Graded.N400.GradeCharge
import all Erdos272.Certificates.N750.SpanCredit
import all Erdos272.Counting.N1160.TwinBlocks

@[expose] public section
namespace JSP233.GradeThree
open StarCompletion APGeometry APCount41 MarkedPairCount20258
open FocalWindow (cover)
open VisibleWindow (touches)
open scoped Classical
set_option autoImplicit false

/-- Choose the least right endpoint. Cores meeting the chosen member
contain that endpoint or one of its marks. The other cores all avoid
the chosen member, so the one-sided estimate applies to them. -/
private theorem sparse {A : Finset (Finset ℤ)} {P : Finset ℤ → Finset ℤ} {d : ℤ} {D u : ℕ}
    (nonempty : ∀ S∈A,(P S).Nonempty) (step : ∀ S∈A,∃ p,APAt d p (P S))
    (meet : ∀ S∈A,∀ T∈A,(S∩T).Nonempty)
    (few : ∀ S∈A,(S\P S).card≤1)
    (depth : ∀ t,(A.filter (fun S => t∈P S)).card≤D)
    (outer : ∀ x,(A.filter (fun S => x∈S\P S)).card≤u) :
    A.card≤3*D+u := by
  rcases A.eq_empty_or_nonempty with e|ne
  · simp [e]
  obtain ⟨S,hs,least⟩ := Finset.exists_min_image A (fun T => High (P T)) ne
  let B := A.filter fun T => ¬(P T∩S).Nonempty
  have sub : B⊆A := Finset.filter_subset _ _
  have bound : B.card≤D+u := TwinBlocks.one_side
    (fun T ht => nonempty T (sub ht)) (fun T ht => step T (sub ht))
    (fun T ht V hv => meet T (sub ht) V (sub hv)) (fun T ht => few T (sub ht))
    (U:=S) (fun T ht => meet T (sub ht) S hs) (fun _ ht => (Finset.mem_filter.mp ht).2)
    (fun x => (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans (depth x))
    (fun x => (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans (outer x))
  let Y := insert (High (P S)) (S\P S)
  have two : Y.card≤2 := (Finset.card_insert_le ..).trans (Nat.add_le_add_right (few S hs) 1)
  have hit := (hits A Y P (fun x _ => depth x)).trans (Nat.mul_le_mul_right D two)
  refine (Finset.card_le_card ?_).trans ((Finset.card_union_le ..).trans
    ((Nat.add_le_add hit bound).trans (by omega)))
  intro T ht
  by_cases no : ¬(P T∩S).Nonempty
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht,no⟩)
  obtain ⟨y,hy⟩ := not_not.mp no
  obtain ⟨yt,ys⟩ := Finset.mem_inter.mp hy
  apply Finset.mem_union_left
  refine Finset.mem_filter.mpr ⟨ht,?_⟩
  by_cases yp : y∈P S
  · obtain ⟨p,ap⟩ := step S hs
    obtain ⟨q,aq⟩ := step T ht
    exact ⟨_,Finset.mem_inter.mpr ⟨Finset.mem_insert_self ..,
      CoreCleanup208.same_step_intersection_high ap aq (nonempty S hs) (nonempty T ht)
        (least T ht) ⟨y,Finset.mem_inter.mpr ⟨yp,yt⟩⟩⟩⟩
  exact ⟨y,Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨ys,yp⟩),yt⟩⟩

/-- Use the least right endpoint of a block with a common core point,
as in VisibleWindow.pivot. For one exterior point the remaining family
has a three-term bound. -/
theorem pivot {A : Finset (Finset ℤ)} {P : Finset ℤ → Finset ℤ} {J : Finset ℤ} {n d s o u : ℕ}
    (sub : ∀ S∈A,P S⊆Ground n) (nonempty : ∀ S∈A,(P S).Nonempty)
    (step : ∀ S∈A,∃ p,APAt (d:ℤ) p (P S)) (meet : ∀ S∈A,∀ T∈A,(S∩T).Nonempty)
    (size : ∀ S∈A,(S\J).card≤s)
    (limit : ∀ U z, U⊆Ground n → APAt (d:ℤ) z U → z∈U → (U\J).card≤s)
    (avoid : ∀ S∈A,∀ x∈S\P S,x∉J) (few : ∀ S∈A,(S\P S).card≤1)
    (pair : ∀ t x,((A.filter (fun S => t∈P S)).filter (fun S => x∈S\P S)).card≤o)
    (outer : ∀ x,(A.filter (fun S => x∈S\P S)).card≤u) :
    ∃ t,(A.filter (fun S => t∉P S)).card≤3*(s*o)+u := by
  classical
  let blocks := A.powerset.filter (fun C => s*o<C.card ∧ ∃ z,∀ S∈C,z∈P S)
  have info {C} (mem : C∈blocks) : C⊆A ∧ s*o<C.card ∧ ∃ z,∀ S∈C,z∈P S := by
    obtain ⟨inc,rest⟩ := Finset.mem_filter.mp mem
    exact ⟨Finset.mem_powerset.mp inc,rest⟩
  have block {D : Finset (Finset ℤ)} (inc : D⊆A) (big : s*o<D.card) {z} (all : ∀ S∈D,z∈P S) : D∈blocks :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr inc,big,z,all⟩
  have len : ∀ S∈A,(P S).card≤n := fun S hs =>
    (Finset.card_le_card (sub S hs)).trans_eq (ground_card n)
  rcases blocks.eq_empty_or_nonempty with empty|ne
  · have depth (x) : (A.filter (fun S => x∈P S)).card≤s*o := by
      by_contra! big
      have h := block (Finset.filter_subset _ _) big (z:=x) (fun S hs => (Finset.mem_filter.mp hs).2)
      simp [empty] at h
    refine ⟨0,(Finset.card_filter_le ..).trans ?_⟩
    exact sparse nonempty step meet few depth outer
  obtain ⟨C,hC,least⟩ := Finset.exists_min_image blocks (fun D => High (D.biUnion P)) ne
  obtain ⟨sc,many,z,hz⟩ := info hC
  obtain ⟨ap,hit,_⟩ := cover sub step len sc (Finset.card_pos.mp (by omega)) hz
  let U := C.biUnion P
  let R := A.filter fun S => High U∉P S
  have inside : R⊆A := Finset.filter_subset _ _
  have touch := touches meet size pair avoid sc many hz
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
  refine ⟨High U,sparse (A:=R) (fun S hs => nonempty S (inside hs)) (fun S hs => step S (inside hs))
    (fun S hs T ht => meet S (inside hs) T (inside ht)) (fun S hs => few S (inside hs)) ?_
    (fun x => (Finset.card_le_card (Finset.filter_subset_filter _ inside)).trans (outer x))⟩
  · intro x
    change (D x).card≤s*o
    by_cases big : s*o<(D x).card
    swap
    · exact le_of_not_gt big
    have card : (U\J).card≤s := limit U z (by
      intro w hw
      obtain ⟨S,hs,h⟩ := Finset.mem_biUnion.mp hw
      exact sub S (sc hs) h) ap hit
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

end JSP233.GradeThree

namespace JSP233.GradeOmit
open StarCompletion APClasses88404 StrideWindow ConcentratedPopulation20258 SpanWindow
open CoverWindow (zone)
open MarginWindow (nextDen)
open SpanArea (trim acceptable)
open scoped Classical BigOperators
set_option autoImplicit false

def priceAt (n a k r w m : ℕ) :=
  w*m + base n ((100+r)*w) a (radius n a k)+
  base n (100*w) (2*a-min k (a/2)) (nextDen a k)

theorem costAt {n a k r z m : ℕ} {F : Finset (Finset ℤ)} (law : Legal (Ground n) F)
    (w : ℕ) (b : 100*(z+(∑ x∈Ground n,discount n a k (zone F x).card))+
      r*(∑ x∈Ground n,denied n a k (zone F x).card)≤
      100*(n*((n-1)/a+second n a k))+m+r*(n*((n-1)/a))) :
    100*(w*z)+credit n a k r w*(StepAP F 1).card≤priceAt n a k r w m := by
  have h := linear law ((100+r)*w) a (radius n a k) (cutoff n a k)
    (by unfold radius; split <;> omega) (by
      unfold radius cutoff
      by_cases t : upgrade n a k
      · simpa only [ite_eq_left t] using (show acceptable n (share n a (a-k-1)) ((k+2)*((n-1)/a)) from t)
      · simp [t,acceptable])
  have j := linear law (100*w) (2*a-min k (a/2)) (nextDen a k) 0
    (by unfold nextDen; omega) (by simp [acceptable])
  simp only [show ∀ u,trim 0 u=u from fun u => by simp [trim]] at j
  have eq (t : ℕ) : discount n a k t = denied n a k t+
      (if 0<nextDen a k then second n a k-(n-t)/nextDen a k else 0) := by
    unfold discount denied nextDen
    split_ifs <;> omega
  simp_rw [eq] at b
  unfold denied at b
  rw [Finset.sum_add_distrib] at b
  unfold credit priceAt
  unfold second at b
  linarith only [h,j,Nat.mul_le_mul_left w b]

/-- The pointwise interval bound gives a single additive payment for all
strides. No allocation between strides is needed at defect one. -/
def priceOne (n a k r w m : ℕ) :=
  priceAt n a k r w (100*(m+8)*((n-1)/a+second n a k))

theorem costOne {n a k r z m : ℕ} {F : Finset (Finset ℤ)} (law : Legal (Ground n) F)
    (w : ℕ) (b : 100*(z+(∑ x∈Ground n,discount n a k (zone F x).card))+
      r*(∑ x∈Ground n,denied n a k (zone F x).card)≤
      100*(n*((n-1)/a+second n a k))+(100*(m+8)*((n-1)/a+second n a k))+r*(n*((n-1)/a))) :
    100*(w*z)+credit n a k r w*(StepAP F 1).card≤priceOne n a k r w m := by
  exact costAt law w b

end JSP233.GradeOmit
