module

public import Erdos272.Graded.N400.GradeTwice
public import Erdos272.Counting.N1000.VisiblePivot

@[expose] public section
namespace JSP233.GradeContact
open SourceBridge208 FarCapacity112 StarCompletion APGeometry APCount41 MarkedPairCount20258
open FocalWindow (cover)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {A C : Finset (Finset ℤ)} {P : Finset ℤ → Finset ℤ} {J S T : Finset ℤ}
  {n d a b s k o : ℕ} {z : ℤ}

/-- In a large block through z, take the cores with a longer left
half or those with a longer right half. Each such half contains z. -/
def breadth (o a k b : ℕ) :=
  if 2≤o ∧ 2*k+1≤a then b+(b-1)/2 else 2*b

private def part (z : ℤ) (f : Bool) (S : Finset ℤ) :=
  S.filter fun x => if f then x≤z else z≤x

private theorem halves (hz : z∈S) :
    (part z true S).card+(part z false S).card=S.card+1 := by
  have both : part z true S ∩ part z false S={z} := by
    ext x
    simp only [part,Finset.mem_inter,Finset.mem_filter,Finset.mem_singleton,ite_true,
      Bool.false_eq_true,ite_false]
    constructor
    · rintro ⟨⟨_,l⟩,_,r⟩; exact le_antisymm l r
    · rintro rfl; exact ⟨⟨hz,le_rfl⟩,hz,le_rfl⟩
  have all : part z true S ∪ part z false S=S := by
    ext x
    simp only [part,Finset.mem_union,Finset.mem_filter,ite_true,Bool.false_eq_true,ite_false,
      ←and_or_left]
    exact (and_iff_left_iff_imp.mpr fun _ => le_total x z)
  have eq := Finset.card_union_add_card_inter (part z true S) (part z false S)
  rw [both,all,Finset.card_singleton] at eq
  exact eq.symm

private theorem nested {f : Bool}
    (hp : APAt (d:ℤ) z S) (hq : APAt (d:ℤ) z T) (l : z∈S) (r : z∈T) :
    part z f S⊆T ∨ part z f T⊆S := by
  by_cases h : part z f S⊆T
  · exact .inl h
  obtain ⟨x,hx,no⟩ := Finset.not_subset.mp h
  obtain ⟨xs,xd⟩ := Finset.mem_filter.mp hx
  right
  intro y hy
  obtain ⟨yt,yd⟩ := Finset.mem_filter.mp hy
  have eq (u v : ℤ) (su : u∈S) (tv : v∈T) : (d:ℤ)∣v-u := by
    rw [show v-u=(v-z)-(u-z) from by ring]
    exact dvd_sub (apAt_dvd_sub hq r tv) (apAt_dvd_sub hp l su)
  split at xd <;> split at yd <;> try contradiction
  · rcases le_total x y with le|le
    · exact apAt_fill hp xs l le yd (eq _ _ xs yt)
    · exact False.elim (no (apAt_fill hq yt r le xd
        (by simpa only [neg_sub] using dvd_neg.mpr (eq _ _ xs yt))))
  · rcases le_total x y with le|le
    · exact False.elim (no (apAt_fill hq r yt xd le (apAt_dvd_sub hp l xs)))
    · exact apAt_fill hp l xs yd le (apAt_dvd_sub hq r yt)

private theorem paired {f : Bool}
    (hp : APAt (d:ℤ) z S) (hq : APAt (d:ℤ) z T) (l : z∈S) (r : z∈T)
    (p : 2*k+2≤S.card) (q : 2*k+2≤T.card) (u : S.card≤b) (v : T.card≤b)
    (h : S.card<2*(part z f S).card) (g : T.card<2*(part z f T).card) :
    k+1<(S∩T).card ∧ (S∪T).card≤b+(b-1)/2 := by
  have eq := Finset.card_union_add_card_inter S T
  rcases nested (f:=f) hp hq l r with inc|inc
  · have := Finset.card_le_card (Finset.subset_inter
      (show part z f S⊆S from Finset.filter_subset ..) inc)
    omega
  · have := Finset.card_le_card (Finset.subset_inter inc
      (show part z f T⊆T from Finset.filter_subset ..))
    omega

private theorem extract (legal : Legal (Ground n) A)
    (core : ∀ S∈A,MaximumAPCore S (P S))
    (step : ∀ S∈A,∃ p,APAt (d:ℤ) p (P S))
    (large : ∀ S∈A,a+1≤(P S).card) (len : ∀ S∈A,(P S).card≤b)
    (few : ∀ S∈A,(S\P S).card≤k) (low : 2*k+1≤a)
    (inc : C⊆A) (many : 2*s<C.card) (hit : ∀ S∈C,z∈P S) :
    ∃ E⊆C, s<E.card ∧ (E.biUnion P).card≤b+(b-1)/2 ∧
      ∀ x,(E.filter fun S => x∈S\P S).card≤1 := by
  let first := fun S => (P S).card<2*(part z true (P S)).card
  obtain ⟨E,f,small,big,half⟩ :
      ∃ (E : Finset (Finset ℤ)) (f : Bool),E⊆C ∧ s<E.card ∧
        ∀ S∈E,(P S).card<2*(part z f (P S)).card := by
    by_cases h : s<(C.filter first).card
    · exact ⟨_,true,Finset.filter_subset first C,h,fun _ hs => (Finset.mem_filter.mp hs).2⟩
    have eq := Finset.card_filter_add_card_filter_not (s:=C) first
    refine ⟨_,false,Finset.filter_subset (fun S => ¬first S) C,by omega,?_⟩
    intro S hs
    obtain ⟨m,h⟩ := Finset.mem_filter.mp hs
    have := halves (hit S m)
    unfold first at h
    omega
  have sub := small.trans inc
  have hz (S) (hs : S∈E) := hit S (small hs)
  have ap (S) (hs : S∈E) : APAt (d:ℤ) z (P S) := by
    obtain ⟨_,h⟩ := step S (sub hs)
    exact apAt_rebase h (hz S hs)
  have pair (S) (hs : S∈E) (T) (ht : T∈E) :=
    paired (ap S hs) (ap T ht) (hz S hs) (hz T ht)
      (show 2*k+2≤(P S).card by have := large S (sub hs); omega)
      (show 2*k+2≤(P T).card by have := large T (sub ht); omega)
      (len S (sub hs)) (len T (sub ht)) (half S hs) (half T ht)
  refine ⟨E,small,big,?_,?_⟩
  · obtain ⟨all,mem,_⟩ := cover (fun S h => (core S h).1.trans (legal.1 S h))
      step len sub (Finset.card_pos.mp (by omega)) hz
    let U := E.biUnion P
    have ne : U.Nonempty := ⟨z,mem⟩
    obtain ⟨S,hs,l⟩ := Finset.mem_biUnion.mp (low_spec ne).1
    obtain ⟨T,ht,r⟩ := Finset.mem_biUnion.mp (high_spec ne).1
    refine (Finset.card_le_card ?_).trans (pair S hs T ht).2
    intro x hx
    rcases le_total x z with le|le
    · exact Finset.mem_union_left _ (apAt_fill (ap S hs) l (hz S hs) ((low_spec ne).2 x hx)
        le (apAt_dvd_sub all (low_spec ne).1 hx))
    · exact Finset.mem_union_right _ (apAt_fill (ap T ht) (hz T ht) r le ((high_spec ne).2 x hx)
        (apAt_dvd_sub all mem hx))
  · intro x
    apply Finset.card_le_one.mpr
    intro S hs T ht
    obtain ⟨m,g⟩ := Finset.mem_filter.mp hs
    obtain ⟨p,w⟩ := Finset.mem_filter.mp ht
    by_contra ne
    exact (pair S m T p).1.not_ge (GradeTwice.overlap legal (sub m) (sub p) ne
      (core S (sub m)).1 (core T (sub p)) (ap S m) (ap T p) dvd_rfl
      (Finset.mem_sdiff.mp g).1 w (few T (sub p)))

/-- The reduced block still meets every member. Later tests for depth
may use the original blocks, since the right endpoint only moved left. -/
theorem contract (legal : Legal (Ground n) A)
    (core : ∀ S∈A,MaximumAPCore S (P S))
    (step : ∀ S∈A,∃ p,APAt (d:ℤ) p (P S)) (meet : ∀ S∈A,∀ T∈A,(S∩T).Nonempty)
    (size : ∀ S∈A,(S\J).card≤s)
    (large : ∀ S∈A,a+1≤(P S).card) (len : ∀ S∈A,(P S).card≤b)
    (avoid : ∀ S∈A,∀ x∈S\P S,x∉J) (few : ∀ S∈A,(S\P S).card≤k)
    (pair : ∀ t x,((A.filter (fun S => t∈P S)).filter (fun S => x∈S\P S)).card≤o)
    (inc : C⊆A) (many : s*o<C.card) (common : ∀ S∈C,z∈P S) :
    ∃ E⊆C,E.Nonempty ∧ (E.biUnion P).card≤breadth o a k b ∧
      ∀ S∈A,(S∩E.biUnion P).Nonempty := by
  unfold breadth
  split
  swap
  · have ne := Finset.card_pos.mp (show 0<C.card by omega)
    have h := cover (fun S g => (core S g).1.trans (legal.1 S g)) step len inc ne common
    exact ⟨C,Finset.Subset.refl _,ne,h.2.2.trans (min_le_left ..),
      VisibleWindow.touches meet size pair avoid inc many common⟩
  next ok =>
    obtain ⟨E,sub,big,width,one⟩ := extract legal core step large len few ok.2 inc
      ((Nat.mul_le_mul_right s ok.1).trans_lt (by rw [Nat.mul_comm]; exact many)) common
    refine ⟨E,sub,Finset.card_pos.mp (by omega),width,?_⟩
    intro S hs
    by_contra miss
    apply big.not_ge
    have count := hits E (S\J) (fun T => T\P T) (v:=1) (fun x _ => one x)
    apply (Finset.card_le_card ?_).trans (count.trans (by simpa using size S hs))
    intro T ht
    have mem := inc (sub ht)
    obtain ⟨x,hx⟩ := meet S hs T mem
    obtain ⟨xs,xt⟩ := Finset.mem_inter.mp hx
    have mark : x∈T\P T := Finset.mem_sdiff.mpr ⟨xt,
      fun h => miss ⟨x,Finset.mem_inter.mpr ⟨xs,Finset.mem_biUnion.mpr ⟨T,ht,h⟩⟩⟩⟩
    exact Finset.mem_filter.mpr ⟨ht,x,Finset.mem_inter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨xs,avoid T mem x mark⟩,mark⟩⟩

end JSP233.GradeContact
