module

public import Erdos272.Counting.N3400.CoverSites

@[expose] public section
namespace JSP233.SpanArea
open StarCompletion APGeometry APCount41 APClasses88404 APClassFrame88404
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

variable {n : ℕ} {F : Finset (Finset ℤ)} {S : Finset ℤ}

open CoverWindow (cover segment zone)
private theorem hit (h : S∈StepAP F 1) {x z : ℤ} (hx : x∈S) (hz : z∈S) : z∈cover F x :=
  Finset.mem_biUnion.mpr ⟨S,Finset.mem_filter.mpr ⟨h,hx⟩,hz⟩

def trim (δ w : ℕ) := if δ≤w then w else 0
abbrev acceptable (n y δ : ℕ) := 9*(9000*δ)^2≤4*(8100+y)*y*n^2

private theorem side (y δ : ℕ) (K : Finset (Finset ℤ)) (f g : Finset ℤ → ℤ)
    (inj : ∀ S∈K, ∀ T∈K, f S=f T → g S=g T → S=T)
    (dis : Disjoint (K.image f) (K.image g))
    (rect : ∀ x∈K.image f, K.image f⊆cover F x)
    (edge : ∀ S∈K, g S∈cover F (f S)) :
    27000*((K.image f).card^2+K.card)≤
      2*(∑ x∈K.image f,max (9000*trim δ (zone F x).card) (y*n))+
      max (9000*((K.image f).card+(K.image g).card)) (27000*δ-2*y*n)*(K.image f).card := by
  let C := max (9000*((K.image f).card+(K.image g).card)) (27000*δ-2*y*n)
  have point (x) (hx : x∈K.image f) :
      27000*((K.image f).card+(K.filter fun S => f S=x).card)≤
      2*max (9000*trim δ (zone F x).card) (y*n)+C := by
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
    have subw := Finset.card_le_card (Finset.subset_insert x (cover F x))
    have subg := Finset.card_le_card smaller
    rw [Finset.card_image_of_injOn distinct] at subg
    change (cover F x).card≤(zone F x).card at subw
    dsimp only [H] at cap subg
    unfold trim C
    rw [Nat.mul_assoc 2 y n]
    split <;> omega
  have sum := Finset.sum_le_sum point
  have map : Set.MapsTo f K (K.image f) := fun _ h => Finset.mem_image_of_mem f h
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
    Finset.sum_const,Finset.sum_const,smul_eq_mul,smul_eq_mul,
    ←Finset.card_eq_sum_card_fiberwise map,←sq,mul_comm _ C] at sum
  exact sum

/-- A narrow zone can lose the full span term. Completing the square
absorbs this loss as long as the discriminant has the required sign. -/
private theorem tangent (n y δ u : ℕ) (ok : acceptable n y δ) :
    90*max (9000*u) (27000*δ-2*y*n)*u+180*y*n*u≤
      (810000+100*y)*u^2+81*y*n^2 := by
  rcases le_total (27000*δ-2*y*n) (9000*u) with le|le
  · rw [max_eq_left le]
    have b : 180*n*u≤100*u^2+81*n^2 := by
      exact_mod_cast (show 180*(n:ℤ)*u≤100*(u:ℤ)^2+81*(n:ℤ)^2 by
        nlinarith only [sq_nonneg (10*(u:ℤ)-9*n)])
    nlinarith only [Nat.mul_le_mul_left y b]
  rw [max_eq_right le]
  by_cases e : 2*y*n≤27000*δ
  swap
  · have : u=0 := by omega
    simp [this]
  have p : 27000*δ-2*y*n+2*y*n=27000*δ := Nat.sub_add_cancel e
  have bound : 2430000*δ*u≤(810000+100*y)*u^2+81*y*n^2 := by
    unfold acceptable at ok
    apply le_of_mul_le_mul_left _ (show 0<8100+y by omega)
    have sq : 2430000*(8100+y)*δ*u≤100*(8100+y)^2*u^2+121500^2*δ^2 := by
      exact_mod_cast (show 2430000*(8100+(y:ℤ))*δ*u≤
        100*(8100+(y:ℤ))^2*(u:ℤ)^2+121500^2*(δ:ℤ)^2 by
        nlinarith only [sq_nonneg (10*(8100+(y:ℤ))*u-121500*δ)])
    nlinarith only [sq,ok]
  nlinarith only [bound,congrArg (· * u) p]

private theorem square (n a b k z y δ : ℕ) (hy : y≤4050) (ok : acceptable n y δ)
    (pairs : k≤a*b)
    (h : 27000*(a^2+b^2+2*k)+2*y*n*n≤
      2*z+max (9000*(a+b)) (27000*δ-2*y*n)*(a+b)+2*y*n*(a+b)) :
    (6480000-400*y)*k+99*y*n*n≤180*z := by
  have q : (6480000-400*y)+400*y=6480000 := by omega
  have p : (405000-100*y)+100*y=405000 := by omega
  have sq : (a+b)^2≤2*(a^2+b^2) := by
    exact_mod_cast (show ((a:ℤ)+b)^2≤2*((a:ℤ)^2+(b:ℤ)^2) by
      nlinarith only [sq_nonneg ((a:ℤ)-b)])
  have le : 4*k≤(a+b)^2 := by nlinarith only [pairs,sq]
  nlinarith only [h,sq,tangent n y δ (a+b) ok,Nat.mul_le_mul_left (405000-100*y) le,
    congrArg (· * k) q,congrArg (· * k) p,congrArg (· * (a+b)^2) p]

/-- The unused sites still contribute a uniform floor, determined by
the stride cap. The two endpoint images account for the remaining cost. -/
theorem floor_area (law : Legal (Ground n) F) (y δ : ℕ) (hy : y≤4050) (ok : acceptable n y δ) :
    (6480000-400*y)*(StepAP F 1).card+99*y*n*n≤
      180*(∑ x∈Ground n,max (9000*trim δ (zone F x).card) (y*n))+(3240000-200*y)*(n+1) := by
  let f (x : ℤ) := max (9000*trim δ (zone F x).card) (y*n)
  have price (x : ℤ) : y*n≤f x := le_max_right ..
  rcases (StepAP F 1).eq_empty_or_nonempty with empty|ne
  · rw [empty,Finset.card_empty,mul_zero]
    have b := Finset.sum_le_sum (s:=Ground n) (fun x _ => price x)
    rw [Finset.sum_const,smul_eq_mul,ground_card] at b
    change 0+99*y*n*n≤180*(∑ x∈Ground n,f x)+(3240000-200*y)*(n+1)
    nlinarith only [b,Nat.zero_le ((3240000-200*y)*(n+1)),Nat.zero_le (∑ x∈Ground n,f x)]
  obtain ⟨c,_,root⟩ := common_root law ne
  have ends (S) (hs : S∈StepAP F 1) : Low S≤c ∧ c≤High S :=
    Finset.mem_Icc.mp (show c∈Finset.Icc (Low S) (High S) from segment hs ▸ root S hs)
  have iden (S) (s : S∈StepAP F 1) (T) (t : T∈StepAP F 1) (l : Low S=Low T) (r : High S=High T) :
      S=T := (segment s).trans ((congrArg₂ Finset.Icc l r).trans (segment t).symm)
  -- Discard the fibre on the shorter side of the common point.
  let keep := fun S : Finset ℤ => if 2*c≤(n:ℤ)+1 then c<High S else Low S<c
  let K := (StepAP F 1).filter keep
  let E := (StepAP F 1).filter fun S => ¬keep S
  have sub : K⊆StepAP F 1 := Finset.filter_subset _ _
  have lo (S) (hs : S∈StepAP F 1) := (low_spec ⟨c,root S hs⟩).1
  have hi (S) (hs : S∈StepAP F 1) := (high_spec ⟨c,root S hs⟩).1
  have lost : 2*E.card≤n+1 := by
    by_cases left : 2*c≤(n:ℤ)+1
    · have a : Set.MapsTo Low E (Finset.Icc 1 c) := by
        intro S hs
        have h := (Finset.mem_filter.mp hs).1
        exact Finset.mem_Icc.mpr ⟨((mem_ground n _).mp (law.1 S (subset F 1 h) (lo S h))).1,(ends S h).1⟩
      have b : Set.InjOn Low (E : Set (Finset ℤ)) := by
        intro S hs T ht e
        obtain ⟨s,z⟩ := Finset.mem_filter.mp hs
        obtain ⟨t,w⟩ := Finset.mem_filter.mp ht
        simp only [keep,ite_eq_left left] at z w
        exact iden S s T t e (by have := ends S s; have := ends T t; omega)
      have := Finset.card_le_card_of_injOn Low a b
      rw [Int.card_Icc] at this
      omega
    have a : Set.MapsTo High E (Finset.Icc c (n:ℤ)) := by
      intro S hs
      have h := (Finset.mem_filter.mp hs).1
      exact Finset.mem_Icc.mpr ⟨(ends S h).2,((mem_ground n _).mp (law.1 S (subset F 1 h) (hi S h))).2⟩
    have b : Set.InjOn High (E : Set (Finset ℤ)) := by
      intro S hs T ht e
      obtain ⟨s,z⟩ := Finset.mem_filter.mp hs
      obtain ⟨t,w⟩ := Finset.mem_filter.mp ht
      simp only [keep,ite_eq_right left] at z w
      exact iden S s T t (by have := ends S s; have := ends T t; omega) e
    have := Finset.card_le_card_of_injOn High a b
    rw [Int.card_Icc] at this
    omega
  have dis : Disjoint (K.image Low) (K.image High) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨S,s,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨T,t,e⟩ := Finset.mem_image.mp hy
    have si := (Finset.mem_filter.mp s).2
    have ti := (Finset.mem_filter.mp t).2
    have := ends S (sub s)
    have := ends T (sub t)
    unfold keep at si ti
    split at si <;> split at ti <;> omega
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
  have left := side (F:=F) (n:=n) y δ K Low High (fun S s T t => iden S (sub s) T (sub t)) dis (by
    intro x hx y hy
    obtain ⟨S,s,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨T,t,rfl⟩ := Finset.mem_image.mp hy
    exact (links S s T t).1) (fun S s => hit (sub s) (lo S (sub s)) (hi S (sub s)))
  have right := side (F:=F) (n:=n) y δ K High Low (fun S s T t r l => iden S (sub s) T (sub t) l r) dis.symm (by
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
  let J := K.image Low∪K.image High
  have cap := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun x => f x-y*n) inc (fun _ _ _ => Nat.zero_le _)
  have shift (U : Finset ℤ) :
      (∑ x∈U, (f x-y*n))+U.card*(y*n)=∑ x∈U,f x := by
    rw [show U.card*(y*n)=∑ _x∈U,y*n by simp,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ => Nat.sub_add_cancel (price x))
  have big := shift (Ground n)
  rw [ground_card] at big
  have small := shift J
  dsimp only [J] at small cap
  rw [Finset.card_union_of_disjoint dis,Finset.sum_union dis] at small
  rw [Finset.sum_union dis] at small cap
  rw [add_comm (K.image High).card (K.image Low).card] at right
  have pairs : K.card≤(K.image Low).card*(K.image High).card := by
    rw [←Finset.card_product]
    exact Finset.card_le_card_of_injOn (fun S => (Low S,High S))
      (fun _ h => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ h,Finset.mem_image_of_mem _ h⟩)
      (fun S s T t e => iden S (sub s) T (sub t) (Prod.mk.inj e).1 (Prod.mk.inj e).2)
  have total : K.card+E.card=(StepAP F 1).card := Finset.card_filter_add_card_filter_not (s:=StepAP F 1) _
  have b := square n _ _ _ (∑ x∈Ground n,f x) y δ hy ok pairs (by
    dsimp only [f] at big small cap ⊢
    nlinarith only [cap,small,big,left,right])
  have p : (6480000-400*y)=2*(3240000-200*y) := by omega
  rw [←total,Nat.mul_add]
  dsimp only [f] at b
  nlinarith only [b,Nat.mul_le_mul_left (3240000-200*y) lost,congrArg (· * E.card) p]

#print axioms floor_area
end
end JSP233.SpanArea
