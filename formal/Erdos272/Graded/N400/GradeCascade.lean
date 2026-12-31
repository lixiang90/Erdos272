module

public import Erdos272.Graded.N400.GradeInversion

@[expose] public section
namespace JSP233.GradeBracket
open StarCompletion APGeometry APCount41 APClasses88404
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {n : ℕ} {F K : Finset (Finset ℤ)} {X : Finset ℤ}
  {L H : Finset ℤ → ℤ} {c : ℤ}

/-- Charge at most once per distinct column. In any row with a repeated
column, the repeated entries are all within one stride of the row maximum. -/
private theorem rows (g : ∀ I∈K,∀ J∈K,L I=L J → H I=H J → I=J) (Y : Finset ℤ) (D : ℤ → ℕ)
    (f : ℤ → ℤ) (inj : Function.Injective f)
    (ord : ∀ I∈K,∀ J∈K,L I∈Y → f (L I)<f (L J) → f (H I)<f (H J)+D (L I)) :
    (K.filter (fun I => L I∈Y)).card≤(K.image H).card+∑ x∈Y,D x := by
  let A := K.filter (fun I => L I∈Y)
  let dup (I) := ∃ J∈K, H I=H J ∧ f (L I)<f (L J)
  let R := A.filter dup
  let V := A.filter (fun I => ¬dup I)
  have sub : A⊆K := Finset.filter_subset _ _
  have single : Set.InjOn H (V : Set (Finset ℤ)) := by
    intro I hi J hj same
    obtain ⟨a,p⟩ := Finset.mem_filter.mp hi
    obtain ⟨b,q⟩ := Finset.mem_filter.mp hj
    rcases lt_trichotomy (f (L I)) (f (L J)) with lt|eq|gt
    · exact False.elim (p ⟨J,sub b,same,lt⟩)
    · exact g I (sub a) J (sub b) (inj eq) same
    exact False.elim (q ⟨I,sub a,same.symm,gt⟩)
  have col : V.card≤(K.image H).card := by
    rw [← Finset.card_image_of_injOn single]
    exact Finset.card_le_card (Finset.image_mono H ((Finset.filter_subset _ _).trans sub))
  have cap (x) (_ : x∈Y) : (R.filter fun I => L I=x).card≤D x := by
    let C := R.filter (fun I => L I=x)
    have key (I) (i : I∈C) : I∈K ∧ L I∈Y ∧ dup I ∧ L I=x := by
      obtain ⟨m,h⟩ := Finset.mem_filter.mp i
      obtain ⟨u,p⟩ := Finset.mem_filter.mp m
      exact ⟨sub u,(Finset.mem_filter.mp u).2,p,h⟩
    rcases C.eq_empty_or_nonempty with empty|ne
    · change C.card≤_; simp [empty]
    obtain ⟨U,u,least⟩ := Finset.exists_min_image C (f ∘ H) ne
    obtain ⟨_,_,⟨J,j,eq,lt⟩,a⟩ := key _ u
    let b := f (H U)
    have small : C.card≤(Finset.Ico b (b+D x)).card := by
      refine Finset.card_le_card_of_injOn (f ∘ H) ?_ ?_
      · intro I i
        obtain ⟨m,y,_,e⟩ := key _ i
        have le := ord _ m _ j y (by rwa [e,←a])
        rw [←eq,e] at le
        exact Finset.mem_Ico.mpr ⟨least _ i,le⟩
      intro I i T t same
      obtain ⟨m,_,_,e⟩ := key _ i
      obtain ⟨q,_,_,r⟩ := key _ t
      exact g _ m _ q (e.trans r.symm) (inj same)
    rw [Int.card_Ico] at small
    change C.card≤_
    omega
  have maps : Set.MapsTo L R Y := fun _ h =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
  have sum := Finset.sum_le_sum cap
  rw [← Finset.card_eq_sum_card_fiberwise maps] at sum
  have split : R.card+V.card=A.card := Finset.card_filter_add_card_filter_not _
  change A.card≤_
  omega

/-- Give the common endpoint to the right-hand projection when it is
marked. It stays available on the left, so only one extra row is needed. -/
theorem cascade (law : Legal (Ground n) F) (dense : n*n<12*(StepAP F 1).card)
    (D : ℤ → ℕ) (sub : X⊆Ground n) (root : ∀ I∈StepAP F 1,c∈I)
    (w : ∀ x∈X,Witness n (D x) (StepAP F 1) Low High x) :
    4*(StepAP F 1).card≤(n-X.card+1)^2+4*(n+1+∑ x∈X,D x) := by
  let K := StepAP F 1
  let U := Ground n\X
  let L := X.filter fun x => x<c
  let R := X.filter fun x => ¬x<c
  have ends (I) (i : I∈K) : Low I≤c ∧ c≤High I :=
    Finset.mem_Icc.mp (by rw [←CoverWindow.segment i];exact root I i)
  have g : Family n K Low High := intervals law
  have forward := rows g.inj L D id Function.injective_id (fun I i J j m =>
    ordered g dense i j (w _ (Finset.mem_filter.mp m).1))
  have backward : (K.filter (fun I => High I∈R)).card≤(K.image Low).card+∑ x∈R,D x := by
    have swap : Family n K (turn n ∘ High) (turn n ∘ Low) := g.reflect
    have inj : Function.Injective (turn n) := by intro a b h; unfold turn at h;omega
    have gh : ∀ I∈K,∀ J∈K, High I=High J → Low I=Low J → I=J :=
      fun I i J j a b => g.inj _ i _ j b a
    exact rows gh R D (turn n) inj (fun I i J j m =>
      ordered swap dense i j (reflect (w _ (Finset.mem_filter.mp m).1)))
  let V := U.filter fun x => x<c
  let A := insert c V
  let B := U.filter fun x => c≤x
  let C := K.filter fun I => Low I∈A ∧ High I∈B
  have inj : C.card≤A.card*B.card := by
    rw [← Finset.card_product]
    exact Finset.card_le_card_of_injOn (fun I => (Low I,High I)) (fun I i =>
      Finset.mem_product.mpr (Finset.mem_filter.mp i).2) (fun I i J j h =>
      g.inj I (Finset.mem_filter.mp i).1 J (Finset.mem_filter.mp j).1
        (congrArg Prod.fst h) (congrArg Prod.snd h))
  have bound (P Q V : Finset ℤ) (a : P⊆V) (b : Q⊆V)
      (l : ∀ x∈P,x≤c) (r : ∀ x∈Q,c≤x) : P.card+Q.card≤V.card+1 := by
    have h := Finset.card_le_card (Finset.union_subset a b)
    have j : (P∩Q).card≤1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      obtain ⟨i,k⟩ := Finset.mem_inter.mp hx
      obtain ⟨u,v⟩ := Finset.mem_inter.mp hy
      exact ((l x i).antisymm (r x k)).trans ((r y v).antisymm (l y u))
    have := Finset.card_union_add_card_inter P Q
    omega
  have uv : A.card+B.card≤U.card+1 := by
    have h : V.card+B.card=U.card := by
      simpa only [not_lt] using (Finset.card_filter_add_card_filter_not (s:=U) (fun x => x<c))
    have u : A.card≤V.card+1 := Finset.card_insert_le ..
    omega
  have l (I) (i : I∈K) : Low I∈Ground n :=
    law.1 I (subset F 1 i) (low_spec ⟨c,root I i⟩).1
  have r (I) (i : I∈K) : High I∈Ground n :=
    law.1 I (subset F 1 i) (high_spec ⟨c,root I i⟩).1
  have all := bound (K.image Low) (K.image High) (Ground n)
    (Finset.image_subset_iff.mpr l) (Finset.image_subset_iff.mpr r)
    (by intro x h; obtain ⟨I,i,rfl⟩ := Finset.mem_image.mp h; exact (ends I i).1)
    (by intro x h; obtain ⟨I,i,rfl⟩ := Finset.mem_image.mp h; exact (ends I i).2)
  have part : K⊆C∪((K.filter (fun I => Low I∈L))∪K.filter (fun I => High I∈R)) := by
    intro I i
    obtain ⟨a,b⟩ := ends I i
    by_cases u : High I∈X
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨i,Finset.mem_filter.mpr ⟨u,by omega⟩⟩))
    by_cases h : Low I∈L
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨i,h⟩))
    refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨i,?_,Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨r I i,u⟩,b⟩⟩)
    rcases a.eq_or_lt with e|lt
    · exact Finset.mem_insert.mpr (.inl e)
    have no : Low I∉X := fun p => h (Finset.mem_filter.mpr ⟨p,lt⟩)
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨l I i,no⟩,lt⟩)
  have totals := (Finset.card_le_card part).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add_left (Finset.card_union_le ..) _))
  have cost : (∑ x∈L,D x)+(∑ x∈R,D x)=∑ x∈X,D x := Finset.sum_filter_add_sum_filter_not ..
  rw [ground_card] at all
  have sq : 4*(A.card*B.card)≤(U.card+1)^2 := by
    have e : 4*(A.card*B.card)≤(A.card+B.card)^2 := by
      exact_mod_cast (show 4*((A.card:ℤ)*B.card)≤((A.card:ℤ)+B.card)^2 by
        nlinarith only [sq_nonneg ((A.card:ℤ)-B.card)])
    exact e.trans (Nat.pow_le_pow_left uv _)
  rw [show U.card=n-X.card by unfold U; rw [Finset.card_sdiff_of_subset sub,ground_card]] at sq
  change 4*K.card≤_
  omega

end JSP233.GradeBracket
