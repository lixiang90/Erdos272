module

public import Erdos272.Counting.N4000.IntervalCount
public import Erdos272.Counting.N4000.IntervalSites

@[expose] public section
namespace JSP233.CoverWindow
open StarCompletion APGeometry APCount41 APClasses88404 APClassFrame88404
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

variable {n : ℕ} {F : Finset (Finset ℤ)} {S : Finset ℤ}

def cover (F : Finset (Finset ℤ)) (x : ℤ) :=
  ((StepAP F 1).filter fun S => x∈S).biUnion id

theorem segment (h : S∈StepAP F 1) : S=Finset.Icc (Low S) (High S) := by
  have ne := Finset.card_pos.mp (show 0<S.card by have := card_two h; omega)
  obtain ⟨p,_,l,r,e⟩ := ap_at h
  have eq : S=Finset.Icc l r := by ext z; simp [e]
  have ll := Finset.mem_Icc.mp (show Low S∈Finset.Icc l r from eq ▸ (low_spec ne).1)
  have rr := Finset.mem_Icc.mp (show High S∈Finset.Icc l r from eq ▸ (high_spec ne).1)
  ext z
  constructor
  · exact fun hz => Finset.mem_Icc.mpr ⟨(low_spec ne).2 z hz,(high_spec ne).2 z hz⟩
  · intro hz
    rw [eq]
    obtain ⟨a,b⟩ := Finset.mem_Icc.mp hz
    exact Finset.mem_Icc.mpr ⟨ll.1.trans a,b.trans rr.2⟩

theorem cover_sub (law : Legal (Ground n) F) (x : ℤ) : cover F x⊆Ground n := by
  intro y hy
  obtain ⟨S,hs,m⟩ := Finset.mem_biUnion.mp hy
  exact law.1 S (subset F 1 (Finset.mem_filter.mp hs).1) m

private theorem hit (h : S∈StepAP F 1) {x z : ℤ} (hx : x∈S) (hz : z∈S) : z∈cover F x :=
  Finset.mem_biUnion.mpr ⟨S,Finset.mem_filter.mpr ⟨h,hx⟩,hz⟩

/-- Two of the intervals through x cover every other such interval. -/
theorem extremes {x : ℤ} (ne : (cover F x).Nonempty) :
    ∃ I∈StepAP F 1, ∃ J∈StepAP F 1, x∈I ∧ x∈J ∧ cover F x=I∪J ∧
      cover F x=Finset.Icc (Low I) (High J) := by
  let C := (StepAP F 1).filter fun S => x∈S
  have neC : C.Nonempty := by
    obtain ⟨z,hz⟩ := ne
    obtain ⟨U,h,_⟩ := Finset.mem_biUnion.mp hz
    exact ⟨U,h⟩
  obtain ⟨I,i,lo⟩ := Finset.exists_min_image C Low neC
  obtain ⟨J,j,hi⟩ := Finset.exists_max_image C High neC
  obtain ⟨im,ix⟩ := Finset.mem_filter.mp i
  obtain ⟨jm,jx⟩ := Finset.mem_filter.mp j
  have a : cover F x⊆Finset.Icc (Low I) (High J) := by
    intro z hz
    obtain ⟨U,h,m⟩ := Finset.mem_biUnion.mp hz
    have e : U.Nonempty := ⟨x,(Finset.mem_filter.mp h).2⟩
    exact Finset.mem_Icc.mpr ⟨(lo U h).trans ((low_spec e).2 z m),((high_spec e).2 z m).trans (hi U h)⟩
  have b : Finset.Icc (Low I) (High J)⊆I∪J := by
    intro z hz
    obtain ⟨l,r⟩ := Finset.mem_Icc.mp hz
    rcases le_total z x with h|h
    · apply Finset.mem_union_left
      rw [segment im]
      exact Finset.mem_Icc.mpr ⟨l,h.trans ((high_spec ⟨x,ix⟩).2 x ix)⟩
    · apply Finset.mem_union_right
      rw [segment jm]
      exact Finset.mem_Icc.mpr ⟨((low_spec ⟨x,jx⟩).2 x jx).trans h,r⟩
  have d : I∪J⊆cover F x := Finset.union_subset (fun _ m => hit im ix m) (fun _ m => hit jm jx m)
  exact ⟨I,im,J,jm,ix,jx,Finset.Subset.antisymm (a.trans b) d,Finset.Subset.antisymm a (b.trans d)⟩

private theorem side (K : Finset (Finset ℤ)) (f g : Finset ℤ → ℤ)
    (inj : ∀ S∈K, ∀ T∈K, f S=f T → g S=g T → S=T)
    (dis : Disjoint (K.image f) (K.image g))
    (rect : ∀ x∈K.image f, K.image f⊆cover F x)
    (edge : ∀ S∈K, g S∈cover F (f S)) :
    (K.image f).card^2+K.card≤∑ x∈K.image f,(cover F x).card := by
  have point (x) (hx : x∈K.image f) :
      (K.image f).card+(K.filter fun S => f S=x).card≤(cover F x).card := by
    let H := K.filter fun S => f S=x
    have distinct : Set.InjOn g (H : Set (Finset ℤ)) := by
      intro S hs T ht h
      obtain ⟨s,e⟩ := Finset.mem_filter.mp hs
      obtain ⟨t,z⟩ := Finset.mem_filter.mp ht
      exact inj S s T t (e.trans z.symm) h
    have smaller : H.image g⊆K.image g := Finset.image_mono g (Finset.filter_subset _ _)
    have sub : H.image g⊆cover F x := by
      intro y hy
      obtain ⟨S,h,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨m,rfl⟩ := Finset.mem_filter.mp h
      exact edge S m
    have cap := Finset.card_le_card (Finset.union_subset (rect x hx) sub)
    rw [Finset.card_union_of_disjoint (dis.mono_right smaller),Finset.card_image_of_injOn distinct] at cap
    exact cap
  have sum := Finset.sum_le_sum point
  have map : Set.MapsTo f K (K.image f) := fun _ h => Finset.mem_image_of_mem f h
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,←Finset.card_eq_sum_card_fiberwise map,←sq] at sum
  exact sum

/-- Keep intervals extending strictly past a common point. The two endpoint
sets are disjoint, and the cover relation contains both squares and both
orientations of every remaining interval. -/
theorem area (law : Legal (Ground n) F) :
    4*(StepAP F 1).card≤(∑ x∈Ground n,(cover F x).card)+4*n := by
  rcases (StepAP F 1).eq_empty_or_nonempty with empty|ne
  · rw [empty,Finset.card_empty,mul_zero]; exact Nat.zero_le _
  obtain ⟨c,_,root⟩ := common_root law ne
  have ends (S) (hs : S∈StepAP F 1) : Low S≤c ∧ c≤High S :=
    Finset.mem_Icc.mp (show c∈Finset.Icc (Low S) (High S) from segment hs ▸ root S hs)
  have iden (S) (s : S∈StepAP F 1) (T) (t : T∈StepAP F 1) (l : Low S=Low T) (r : High S=High T) :
      S=T := (segment s).trans ((congrArg₂ Finset.Icc l r).trans (segment t).symm)
  let K := (StepAP F 1).filter fun S => c<High S
  let E := (StepAP F 1).filter fun S => ¬c<High S
  have sub : K⊆StepAP F 1 := Finset.filter_subset _ _
  have lo (S) (hs : S∈StepAP F 1) := (low_spec ⟨c,root S hs⟩).1
  have hi (S) (hs : S∈StepAP F 1) := (high_spec ⟨c,root S hs⟩).1
  have lost : E.card≤n := by
    have a : Set.MapsTo Low E (Ground n) := fun S hs =>
      law.1 S (subset F 1 (Finset.mem_filter.mp hs).1) (lo S (Finset.mem_filter.mp hs).1)
    have b : Set.InjOn Low (E : Set (Finset ℤ)) := by
      intro S hs T ht e
      obtain ⟨s,z⟩ := Finset.mem_filter.mp hs
      obtain ⟨t,w⟩ := Finset.mem_filter.mp ht
      exact iden S s T t e (by have := ends S s; have := ends T t; omega)
    exact (Finset.card_le_card_of_injOn Low a b).trans_eq (ground_card n)
  have dis : Disjoint (K.image Low) (K.image High) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨S,s,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨T,t,e⟩ := Finset.mem_image.mp hy
    have := (Finset.mem_filter.mp t).2
    have := ends S (sub s)
    omega
  have links (S) (s : S∈K) (T) (t : T∈K) :
      Low T∈cover F (Low S) ∧ High T∈cover F (High S) := by
    have ss := sub s
    have tt := sub t
    have := ends S ss
    have := ends T tt
    constructor
    · rcases le_total (Low S) (Low T) with e|e
      · exact hit ss (lo S ss) (by rw [segment ss]; exact Finset.mem_Icc.mpr (by omega))
      · exact hit tt (by rw [segment tt]; exact Finset.mem_Icc.mpr (by omega)) (lo T tt)
    · rcases le_total (High S) (High T) with e|e
      · exact hit tt (by rw [segment tt]; exact Finset.mem_Icc.mpr (by omega)) (hi T tt)
      · exact hit ss (hi S ss) (by rw [segment ss]; exact Finset.mem_Icc.mpr (by omega))
  have left := side (F:=F) K Low High (fun S s T t => iden S (sub s) T (sub t)) dis (by
    intro x hx y hy
    obtain ⟨S,s,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨T,t,rfl⟩ := Finset.mem_image.mp hy
    exact (links S s T t).1) (fun S s => hit (sub s) (lo S (sub s)) (hi S (sub s)))
  have right := side (F:=F) K High Low (fun S s T t r l => iden S (sub s) T (sub t) l r) dis.symm (by
    intro x hx y hy
    obtain ⟨S,s,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨T,t,rfl⟩ := Finset.mem_image.mp hy
    exact (links S s T t).2) (fun S s => hit (sub s) (hi S (sub s)) (lo S (sub s)))
  have inc : K.image Low∪K.image High⊆Ground n := by
    apply Finset.union_subset
    · intro x hx
      obtain ⟨S,s,rfl⟩ := Finset.mem_image.mp hx
      exact law.1 _ (subset F 1 (sub s)) (lo S (sub s))
    · intro x hx
      obtain ⟨S,s,rfl⟩ := Finset.mem_image.mp hx
      exact law.1 _ (subset F 1 (sub s)) (hi S (sub s))
  have cap := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun x => (cover F x).card) inc
    (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_union dis] at cap
  have pairs : K.card≤(K.image Low).card*(K.image High).card := by
    rw [←Finset.card_product]
    exact Finset.card_le_card_of_injOn (fun S => (Low S,High S))
      (fun _ h => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ h,Finset.mem_image_of_mem _ h⟩)
      (fun S s T t e => iden S (sub s) T (sub t) (Prod.mk.inj e).1 (Prod.mk.inj e).2)
  have total : K.card+E.card=(StepAP F 1).card := Finset.card_filter_add_card_filter_not (s:=StepAP F 1) _
  have sq : 2*(K.image Low).card*(K.image High).card≤(K.image Low).card^2+(K.image High).card^2 := by
    exact_mod_cast (show 2*((K.image Low).card:ℤ)*(K.image High).card≤
      ((K.image Low).card:ℤ)^2+((K.image High).card:ℤ)^2 by
        nlinarith only [sq_nonneg (((K.image Low).card:ℤ)-(K.image High).card)])
  nlinarith only [total,lost,pairs,left,right,cap,sq]

#print axioms area
end
end JSP233.CoverWindow
