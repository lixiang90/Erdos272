module

public import Erdos272.Graded.N400.GradeTwice

@[expose] public section
namespace JSP233.GradeTwice
open GradeSolo
open scoped Classical
set_option autoImplicit false

variable {G : Finset ℤ} {A B : Finset (Finset ℤ)} {P : Finset ℤ → Finset ℤ} {f : ℤ → ℤ}

private def splitAt (A B : Finset (Finset ℤ)) (P : Finset ℤ → Finset ℤ)
    (f : ℤ → ℤ) (x z : ℤ) :=
  ∃ S∈marked A P x,∃ T∈marked B P x,
    (∀ i∈S,f i<z) ∧ (∀ j∈P T,z≤f j)

private def first (A B : Finset (Finset ℤ)) (P : Finset ℤ → Finset ℤ)
    (f : ℤ → ℤ) (x : ℤ) := ∃ z,splitAt A B P f x z

/-- Work in both stride classes at once. Three successive choices
give two cores of the same stride, and at most two remaining marks. -/
private theorem five (a : System G A P) (b : System G B P)
    (meet : ∀ S∈A,∀ T∈B,(S∩T).Nonempty) (f : ℤ → ℤ) :
    (G.filter (first (A∪B) (A∪B) P f)).card≤5 := by
  let C := A∪B
  let L := G.filter (first C C P f)
  have only : ∀ S∈C,(S\P S).card≤1 := fun S hs =>
    (Finset.mem_union.mp hs).elim (a.only S) (b.only S)
  have hit (S) (s : S∈C) (T) (t : T∈C) : (S∩T).Nonempty := by
    rcases Finset.mem_union.mp s with s|s <;> rcases Finset.mem_union.mp t with t|t
    · exact a.meet _ s _ t
    · exact meet _ s _ t
    · rw [Finset.inter_comm]; exact meet _ t _ s
    exact b.meet _ s _ t
  have take {R : Finset ℤ} (sub : R⊆L) (ne : R.Nonempty) :
      ∃ x∈R,∃ S∈marked C P x,R.erase x⊆P S := by
    have ex : ∀ x∈R,∃ z,splitAt C C P f x z := fun x h => (Finset.mem_filter.mp (sub h)).2
    choose! u e using ex
    obtain ⟨x,hx,least⟩ := Finset.exists_min_image _ u ne
    obtain ⟨S,s,_,_,left,_⟩ := e x hx
    refine ⟨x,hx,S,s,?_⟩
    intro y hy
    obtain ⟨neq,hy⟩ := Finset.mem_erase.mp hy
    obtain ⟨_,_,T,t,_,right⟩ := e y hy
    obtain ⟨sa,xs⟩ := Finset.mem_filter.mp s
    obtain ⟨tb,yt⟩ := Finset.mem_filter.mp t
    obtain ⟨i,hi⟩ := hit S sa T tb
    obtain ⟨is',it⟩ := Finset.mem_inter.mp hi
    have miss : i∉P T := fun h => (left i is').not_ge ((least _ hy).trans (right i h))
    have iy := Finset.card_le_one.mp (only T tb) i (Finset.mem_sdiff.mpr ⟨it,miss⟩) y yt
    subst i
    by_contra no
    exact neq (Finset.card_le_one.mp (only S sa) y (Finset.mem_sdiff.mpr ⟨is',no⟩) x xs)
  change L.card≤5
  rcases L.eq_empty_or_nonempty with e|g
  · simp [e]
  obtain ⟨x,hx,S,s,inc⟩ := take (Finset.Subset.refl L) g
  have c := Finset.card_erase_add_one hx
  rcases (L.erase x).eq_empty_or_nonempty with e|g
  · rw [e,Finset.card_empty] at c; omega
  obtain ⟨y,hy,T,t,j⟩ := take (Finset.erase_subset ..) g
  have v := Finset.card_erase_add_one hy
  rcases ((L.erase x).erase y).eq_empty_or_nonempty with e|g
  · rw [e,Finset.card_empty] at v; omega
  have i : (L.erase x).erase y⊆P S := (Finset.erase_subset ..).trans inc
  obtain ⟨z,hz,U,u,k⟩ := take ((Finset.erase_subset ..).trans (Finset.erase_subset ..)) g
  have q := Finset.card_erase_add_one hz
  let R := ((L.erase x).erase y).erase z
  have ii : R⊆P S := (Finset.erase_subset ..).trans i
  have jj : R⊆P T := (Finset.erase_subset ..).trans j
  have bound : R.card≤2 := by
    obtain ⟨s,_⟩ := Finset.mem_filter.mp s
    obtain ⟨t,m⟩ := Finset.mem_filter.mp t
    obtain ⟨u,n⟩ := Finset.mem_filter.mp u
    have d := Finset.card_le_card (Finset.subset_inter jj ii)
    have e := Finset.card_le_card (Finset.subset_inter k ii)
    have h := Finset.card_le_card (Finset.subset_inter k jj)
    rcases Finset.mem_union.mp s with s|s
    · rcases Finset.mem_union.mp t with t|t
      · exact d.trans (a.cap T t S s y m (inc hy))
      exact (Finset.mem_union.mp u).elim (fun w => e.trans (a.cap U w S s z n (i hz)))
        (fun w => h.trans (b.cap U w T t z n (j hz)))
    rcases Finset.mem_union.mp t with t|t
    · exact (Finset.mem_union.mp u).elim (fun w => h.trans (a.cap U w T t z n (j hz)))
        (fun w => e.trans (b.cap U w S s z n (i hz)))
    exact d.trans (b.cap T t S s y m (inc hy))
  unfold R at bound
  omega

theorem ten (a : System G A P) (b : System G B P)
    (meet : ∀ S∈A,∀ T∈B,(S∩T).Nonempty) (f : ℤ → ℤ)
    {X : Finset ℤ} (sub : X⊆G)
    (apart : ∀ x∈X,∃ S∈marked A P x,∃ T∈marked B P x,Apart f (P S) (P T)) :
    X.card≤10 := by
  let g := fun x => -f x
  let C := A∪B
  have ne : ∀ S∈C,(P S).Nonempty := fun S hs =>
    (Finset.mem_union.mp hs).elim (a.ne S) (b.ne S)
  have only : ∀ S∈C,(S\P S).card≤1 := fun S hs =>
    (Finset.mem_union.mp hs).elim (a.only S) (b.only S)
  apply (Finset.card_le_card ?_).trans ((Finset.card_union_le ..).trans
    ((Nat.add_le_add (five a b meet f) (five a b meet g)).trans (by decide)))
  intro x hx
  simp only [Finset.mem_union,Finset.mem_filter,sub hx,true_and]
  have side {S T : Finset ℤ} (s : S∈marked C P x) (t : T∈marked C P x)
      (before : Before f (P S) (P T)) : first C C P f x ∨ first C C P g x := by
    obtain ⟨sa,xs⟩ := Finset.mem_filter.mp s
    obtain ⟨tb,xt⟩ := Finset.mem_filter.mp t
    obtain ⟨j,hj,low⟩ := Finset.exists_min_image _ f (ne T tb)
    by_cases left : f x<f j
    · refine Or.inl ⟨f j,S,s,T,t,?_,low⟩
      intro i hi
      by_cases h : i∈P S
      · exact before _ h _ hj
      rwa [Finset.card_le_one.mp (only S sa) i (Finset.mem_sdiff.mpr ⟨hi,h⟩) x xs]
    obtain ⟨i,hi,low'⟩ := Finset.exists_min_image _ g (ne S sa)
    refine Or.inr ⟨g i,T,t,S,s,?_,low'⟩
    intro y hy
    apply neg_lt_neg
    by_cases h : y∈P T
    · exact before i hi y h
    rw [Finset.card_le_one.mp (only T tb) y (Finset.mem_sdiff.mpr ⟨hy,h⟩) x xt]
    exact (before i hi j hj).trans_le (not_lt.mp left)
  obtain ⟨S,s,T,t,h⟩ := apart x hx
  have l : S∈marked C P x := Finset.filter_subset_filter _ Finset.subset_union_left s
  have r : T∈marked C P x := Finset.filter_subset_filter _ Finset.subset_union_right t
  exact h.elim (side l r) (side r l)

end JSP233.GradeTwice
