module

public import Erdos272.Counting.N1800.CosetMarks
public import Erdos272.Foundation.PrivateUnion

@[expose] public section
namespace JSP233.FocalWindow
open StarCompletion APGeometry APCount41 MarkedPairCount20258
open scoped Classical
set_option autoImplicit false

private theorem union_at {P : Finset ℤ → Finset ℤ} {C : Finset (Finset ℤ)} {d t : ℤ}
    (ne : C.Nonempty) (atPoint : ∀ S∈C,APAt d t (P S) ∧ t∈P S) :
    APAt d t (C.biUnion P) ∧ t∈C.biUnion P := by
  classical
  induction C using Finset.induction_on with
  | empty => simp at ne
  | @insert S C hs ih =>
    obtain ⟨ap,mem⟩ := atPoint S (Finset.mem_insert_self ..)
    rcases C.eq_empty_or_nonempty with empty|nonempty
    · subst C; simpa using And.intro ap mem
    obtain ⟨rest,hit⟩ := ih nonempty (fun T ht => atPoint T (Finset.mem_insert_of_mem ht))
    rw [Finset.biUnion_insert]
    refine ⟨?_,Finset.mem_union_left _ mem⟩
    simpa only [APAt,Finset.mem_union] using
      PrivateUnion.union_APAt d t (fun x => x∈P S) (fun x => x∈C.biUnion P) ap rest mem hit

/-- A union of equal-step cores through a point fits in a single residue
class and is covered by the two cores realizing its extreme points. -/
theorem cover {A C : Finset (Finset ℤ)} {P : Finset ℤ → Finset ℤ} {n d s : ℕ}
    (sub : ∀ S∈A,P S⊆Ground n) (step : ∀ S∈A,∃ p,APAt (d:ℤ) p (P S))
    (size : ∀ S∈A,(P S).card≤s) (inside : C⊆A) (ne : C.Nonempty)
    {z : ℤ} (common : ∀ S∈C,z∈P S) :
    APAt (d:ℤ) z (C.biUnion P) ∧ z∈C.biUnion P ∧
      (C.biUnion P).card≤min (2*s) ((n-1)/d+1) := by
  classical
  obtain ⟨ap,hit⟩ := union_at ne (P:=P) (d:=(d:ℤ)) (t:=z) (by
    intro S hs
    obtain ⟨p,hp⟩ := step S (inside hs)
    exact ⟨apAt_rebase hp (common S hs),common S hs⟩)
  let U := C.biUnion P
  have hu : U.Nonempty := ⟨z,hit⟩
  have ground : U⊆Ground n := by
    intro x hx
    obtain ⟨S,hs,h⟩ := Finset.mem_biUnion.mp hx
    exact sub S (inside hs) h
  refine ⟨ap,hit,le_min ?_ ?_⟩
  · obtain ⟨S,hs,low⟩ := Finset.mem_biUnion.mp (low_spec hu).1
    obtain ⟨T,ht,high⟩ := Finset.mem_biUnion.mp (high_spec hu).1
    obtain ⟨p,hp⟩ := step S (inside hs)
    obtain ⟨q,hq⟩ := step T (inside ht)
    have inc : U⊆P S∪P T := by
      intro x hx
      rcases le_total x z with le|le
      · exact Finset.mem_union_left _ (apAt_fill hp low (common S hs) ((low_spec hu).2 x hx) le
          (apAt_dvd_sub ap (low_spec hu).1 hx))
      · exact Finset.mem_union_right _ (apAt_fill hq (common T ht) high le ((high_spec hu).2 x hx)
          (apAt_dvd_sub ap hit hx))
    exact (Finset.card_le_card inc).trans ((Finset.card_union_le ..).trans (by
      rw [two_mul]; exact Nat.add_le_add (size S (inside hs)) (size T (inside ht))))
  · apply (Finset.card_le_card ?_).trans (CosetWindow.line_card (d:=d) (ground hit))
    intro x hx
    exact Finset.mem_filter.mpr ⟨ground hx,apAt_dvd_sub ap hit hx⟩

/-- Given a common core point, a fixed member meets at most s*o members
solely at their exterior points. -/
theorem touches {A C : Finset (Finset ℤ)} {P : Finset ℤ → Finset ℤ} {s o : ℕ}
    (meet : ∀ S∈A,∀ T∈A,(S∩T).Nonempty) (size : ∀ S∈A,S.card≤s)
    (pair : ∀ t x,((A.filter (fun S => t∈P S)).filter (fun S => x∈S\P S)).card≤o)
    (inside : C⊆A) (many : s*o<C.card) {z : ℤ} (common : ∀ S∈C,z∈P S)
    (S) (hs : S∈A) : (S∩C.biUnion P).Nonempty := by
  classical
  by_contra miss
  apply many.not_ge
  have card := hits C S (fun T => T\P T) (v:=o) (by
    intro x _
    apply (Finset.card_le_card ?_).trans (pair z x)
    intro T ht
    obtain ⟨mem,h⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨inside mem,common T mem⟩,h⟩)
  apply (Finset.card_le_card ?_).trans (card.trans (Nat.mul_le_mul_right o (size S hs)))
  intro T ht
  obtain ⟨x,hx⟩ := meet S hs T (inside ht)
  obtain ⟨xs,xt⟩ := Finset.mem_inter.mp hx
  exact Finset.mem_filter.mpr ⟨ht,x,Finset.mem_inter.mpr ⟨xs,Finset.mem_sdiff.mpr
    ⟨xt,fun h => miss ⟨x,Finset.mem_inter.mpr ⟨xs,Finset.mem_biUnion.mpr ⟨T,ht,h⟩⟩⟩⟩⟩⟩

end JSP233.FocalWindow
