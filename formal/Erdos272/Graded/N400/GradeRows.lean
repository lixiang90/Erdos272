module

public import Erdos272.Graded.N400.GradeBlock

@[expose] public section
namespace JSP233.GradeBlock
open StarCompletion GradeWindow GradeMass GradePacking
open FirstSparseCut20258 PrivatePairExistence SourceBridge208 Density41 SparseSmall39
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000

variable {N m s d : ℕ} {F A : Finset (Finset ℤ)} {c x y : ℤ} {P Q T J K : Finset ℤ}

/-- Count rows covered by B. No uniqueness of the chosen hit is needed. -/
theorem by_rows (hit : meets A P) (cap : ∀ x∈P,(A.filter fun S => x∈S).card≤d) :
    A.card≤P.card*d := by
  have cover : A⊆P.biUnion fun x => A.filter fun S => x∈S := by
    intro S hs
    obtain ⟨x,hx⟩ := hit S hs
    exact Finset.mem_biUnion.mpr ⟨x,(Finset.mem_inter.mp hx).2,
      Finset.mem_filter.mpr ⟨hs,(Finset.mem_inter.mp hx).1⟩⟩
  simpa only [Finset.sum_const,smul_eq_mul] using
    (Finset.card_le_card cover).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum cap))

theorem omits (law : Legal (Ground N) F) (cut : Cut N F m c T)
    (pos : 0<m) (hx : x∈Ground N) : ∃ V∈F,x∉V ∧ V.card≤m ∧ meets F V := by
  obtain ⟨V,mem,out,sz⟩ := cut.crooked x hx
  obtain ⟨hv,bad⟩ := Finset.mem_filter.mp mem
  have ne : V.Nonempty := by
    by_contra h
    have emp := Finset.not_nonempty_iff_eq_empty.mp h
    have ht := (actual_sparse_membership.mp cut.omitter).1
    have diff : V≠T := by have := cut.size; rintro rfl; simp [emp] at this; omega
    have h' := isAP_nonempty (law.2 _ hv _ ht diff)
    exact h (h'.mono Finset.inter_subset_left)
  exact ⟨V,hv,out,sz,meets_of_mem law hv ne⟩

/-- In a row through x, either two members split above the class of x,
or an omitter of x hits pairwise disjoint petals. -/
theorem row_cap (law : Legal (Ground N) F) (cut : Cut N F m c T)
    (sub : A⊆F) (top : ∀ S∈A,S.card≤m) (hx : x∈Ground N) (root : ∀ S∈A,x∈S)
    (locked : ∀ S∈A, ∀ U∈A, S≠U → s≤(S∩U).card → Locked F m (S∩U))
    (pair : ∃ S∈A, ∃ U∈A,S≠U ∧ s≤(S∩U).card) : A.card≤m := by
  obtain ⟨S,hs,U,hu,ne,big⟩ := pair
  have cls := locked S hs U hu ne big
  have incl (V) (hv : V∈A) : S∩U⊆V :=
    cls V (sub hv) (top V hv) ⟨x,Finset.mem_inter.mpr
      ⟨Finset.mem_inter.mpr ⟨root S hs,root U hu⟩,root V hv⟩⟩
  obtain ⟨B,hb,out,sz,hit⟩ := omits law cut (by have := top S hs; have := Finset.card_pos.mpr (show S.Nonempty from ⟨x,root S hs⟩); omega) hx
  apply (show A.card≤B.card from by
    suffices cap : ∀ z∈B,(A.filter fun V => z∈V).card≤1 by
      simpa using by_rows (A:=A) (P:=B) (fun V hv => hit V (sub hv)) cap
    intro z hz
    apply Finset.card_le_one_iff.mpr
    intro V W hv hw
    obtain ⟨i,v⟩ := Finset.mem_filter.mp hv
    obtain ⟨j,w⟩ := Finset.mem_filter.mp hw
    by_contra neq
    have joint := locked V i W j neq (big.trans
      (Finset.card_le_card (Finset.subset_inter (incl V i) (incl W j))))
    exact out (joint B hb sz ⟨z,Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨v,w⟩,hz⟩⟩
      (Finset.mem_inter.mpr ⟨root V i,root W j⟩))).trans sz

theorem disjoint_pairs {D : Finset (Finset ℤ)} (law : Legal (Ground N) F)
    (sub : D⊆F) (size : ∀ S∈D,S.card=m) (two : 2<m) (xy : x≠y)
    (both : ∀ S∈D,({x,y}:Finset ℤ)⊆S)
    (big : ∀ S∈D, ∀ U∈D, S≠U → (S∩U).card<3) :
    D.card≤N/(m-2) := by
  have pc : ({x,y}:Finset ℤ).card=2 := by simp [xy]
  let f := fun S : Finset ℤ => S\{x,y}
  have dis : (D : Set (Finset ℤ)).PairwiseDisjoint f := by
    intro S hs U hu ne
    have eq : ({x,y}:Finset ℤ)=S∩U := Finset.eq_of_subset_of_card_le
      (Finset.subset_inter (both S hs) (both U hu)) (by have := big S hs U hu ne; omega)
    exact Finset.disjoint_left.mpr fun z a b => (Finset.mem_sdiff.mp a).2
      (eq.symm ▸ Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp a).1,(Finset.mem_sdiff.mp b).1⟩)
  have inside : D.biUnion f⊆Ground N := Finset.biUnion_subset.mpr
    fun S hs => Finset.sdiff_subset.trans (law.1 S (sub hs))
  have card := Finset.card_le_card inside
  rw [Finset.card_biUnion dis,ground_card,Finset.sum_congr rfl
    (show ∀ S∈D,(f S).card=m-2 from fun S h => by
      unfold f; rw [Finset.card_sdiff_of_subset (both S h),size S h,pc]),
    Finset.sum_const,smul_eq_mul] at card
  exact (Nat.le_div_iff_mul_le (by omega : 0<m-2)).mpr card

/-- A pair supports either disjoint remainders of length m-2 or
a single locked class. Retain the latter cap even on a small ground. -/
def ordinaryCap (n m : ℕ) :=
  let q := max m (n/(m-2))
  min (m*(m*q)) (max (2*(m*q)) (m*(m*m)))

/-- A pair with more than m disjoint petals meets the whole layer.
An m-set avoiding both points would have to hit every petal. -/
theorem petals (law : Legal (Ground N) F) (cut : Cut N F m c T)
    (sub : A⊆F) (size : ∀ S∈A,S.card=m) (two : 2<m)
    (locked : ∀ S∈A, ∀ U∈A, S≠U → 3≤(S∩U).card → Locked F m (S∩U)) :
    A.card≤ordinaryCap N m := by
  let V := fun x : ℤ => A.filter fun S => x∈S
  have row (r : ℕ) (en : m≤r)
      (test : N/(m-2)≤r ∨ ∀ x∈Ground N,∀ y∈Ground N, ¬meets A {x,y})
      (x) (g : x∈Ground N) : (V x).card≤m*r := by
    obtain ⟨U,hv,miss,sz,seen⟩ := omits law cut (by omega) g
    apply le_trans _ (Nat.mul_le_mul_right _ sz)
    apply by_rows (P:=U) (fun S hs => seen S (sub (Finset.mem_filter.mp hs).1))
    intro y hy
    let D := (A.filter fun S => x∈S).filter fun S => y∈S
    have i : D⊆A := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have both (S) (h : S∈D) : ({x,y}:Finset ℤ)⊆S := Finset.insert_subset_iff.mpr ⟨
      (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2,
      Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp h).2⟩
    by_cases big : ∃ S∈D, ∃ U∈D,S≠U ∧ 3≤(S∩U).card
    · exact (row_cap law cut (i.trans sub) (fun S h => (size S (i h)).le) g
        (fun S h => both S h (by simp)) (fun S h U k => locked S (i h) U (i k)) big).trans en
    push Not at big
    have xy : x≠y := by rintro rfl; exact miss hy
    rcases test with eq|skip
    · apply le_trans _ eq
      exact disjoint_pairs law (i.trans sub) (fun S h => size S (i h)) two xy both big
    have no := skip x g y (law.1 U hv hy)
    unfold meets at no
    push Not at no
    obtain ⟨R,hr,h⟩ := no
    have cover := meets_of_mem law (sub hr) (Finset.card_pos.mp (by rw [size R hr]; omega))
    have slim (z) (hz : z∈R) : (D.filter fun S => z∈S).card≤1 := by
      apply Finset.card_le_one.mpr
      intro S hs W hw
      obtain ⟨d,mz⟩ := Finset.mem_filter.mp hs
      obtain ⟨e,wz⟩ := Finset.mem_filter.mp hw
      by_contra ne
      have le := big S d W e ne
      have inc := Finset.subset_inter (both S d) (both W e)
      have eq := Finset.eq_of_subset_of_card_le inc (by simp [xy]; omega)
      exact Finset.nonempty_iff_ne_empty.mp ⟨z,Finset.mem_inter.mpr ⟨hz,eq.symm ▸ Finset.mem_inter.mpr ⟨mz,wz⟩⟩⟩ h
    have bound := by_rows (A:=D) (P:=R) (fun S a => cover S (sub (i a))) slim
    rw [size R hr,Nat.mul_one] at bound
    exact bound.trans en
  have ht := (actual_sparse_membership.mp cut.omitter).1
  have hit := meets_of_mem law ht (Finset.card_pos.mp (by have := cut.size; omega))
  have fromT (r) (all : ∀ x∈Ground N,(V x).card≤m*r) : A.card≤m*(m*r) := by
    apply le_trans _ (Nat.mul_le_mul_right _ cut.size.le)
    exact by_rows (P:=T) (fun S hs => hit S (sub hs)) (fun x hx => all x (law.1 T ht hx))
  have base := row (max m (N/(m-2))) (le_max_left ..) (.inl (le_max_right ..))
  refine le_min (fromT _ base) ?_
  by_cases h : ∀ x∈Ground N,∀ y∈Ground N, ¬meets A {x,y}
  · exact (fromT m (row m le_rfl (.inr h))).trans (le_max_right ..)
  push Not at h
  obtain ⟨x,hx,y,hy,seen⟩ := h
  have span : ({x,y}:Finset ℤ).card≤2 := by
    simpa only [Finset.card_singleton] using Finset.card_insert_le x ({y}:Finset ℤ)
  refine (by_rows (d:=m*max m (N/(m-2))) seen ?_).trans
    ((Nat.mul_le_mul_right _ span).trans (le_max_left ..))
  intro z hz
  exact base z (by simp at hz; rcases hz with rfl|rfl <;> assumption)

theorem ordinary_rows (law : Legal (Ground N) F) (cut : Cut N F m c T)
    (sub : A⊆F) (size : ∀ S∈A,S.card=m) (two : 2<m) (enough : m≤N/(m-2))
    (locked : ∀ S∈A, ∀ U∈A, S≠U → 3≤(S∩U).card → Locked F m (S∩U)) :
    A.card≤m*(m*(N/(m-2))) :=
  by
    have cap := petals law cut sub size two locked
    unfold ordinaryCap at cap
    rw [max_eq_right enough] at cap
    exact cap.trans (min_le_left ..)

end JSP233.GradeBlock
