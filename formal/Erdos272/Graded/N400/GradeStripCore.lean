module

public import Erdos272.Graded.N400.GradeDense

@[expose] public section
namespace JSP233.GradeSmall
open StarCompletion StarResources30 LongTerminal35 APGeometry NonIntervalAP47
open FamilyReflect43 GradeGap
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ}

/-- Intervals and parity intervals with pairwise overlaps of size r
share a progression of length at least floor(r/2). -/
theorem strip {A : Finset (Finset ℤ)} {r : ℕ} (pos : 0<r) (ne : A.Nonempty)
    (grid : ∀ S∈A, ∃ d p, APAt d p S ∧ d≤2)
    (meet : ∀ S∈A, ∀ T∈A, r≤(S∩T).card) :
    ∃ b : ℤ, ∀ S∈A, ∀ i : ℤ, 0 ≤ i → 2*i+2 ≤ r → b+2*i∈S := by
  have nz (S) (hs : S∈A) : S.Nonempty := by
    simpa using Finset.card_pos.mp (pos.trans_le (meet S hs S hs))
  obtain ⟨P,hp,top⟩ := Finset.exists_max_image A
    (fun S => if h : S.Nonempty then S.min' h else 0) ne
  let a := P.min' (nz P hp)
  have cover (S) (hs : S∈A) :
      S.min' (nz S hs)≤a ∧ a+r≤S.max' (nz S hs)+1 := by
    have left := top S hs
    simp only [dite_eq_left (nz S hs), dite_eq_left (nz P hp)] at left
    refine ⟨left,?_⟩
    have inc : P∩S ⊆ Finset.Icc a (S.max' (nz S hs)) := by
      intro x hx
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ (Finset.mem_inter.mp hx).1,
        Finset.le_max' _ _ (Finset.mem_inter.mp hx).2⟩
    have := (meet P hp S hs).trans (Finset.card_le_card inc)
    rw [Int.card_Icc] at this
    omega
  have parity : ∃ b : ℤ, a≤b ∧ b≤a+1 ∧
      ∀ S, ∀ hs : S∈A, ∀ p, APAt 2 p S → 2∣b-S.min' (nz S hs) := by
    by_cases some : ∃ T∈A, ∃ q, APAt 2 q T
    · obtain ⟨T,ht,q,hq⟩ := some
      obtain ⟨b,lo,hi,even⟩ : ∃ b : ℤ, a≤b ∧ b≤a+1 ∧ 2∣b-T.min' (nz T ht) := by
        by_cases h : 2∣a-T.min' (nz T ht)
        · exact ⟨a,le_rfl,by omega,h⟩
        exact ⟨a+1,by omega,le_rfl,by omega⟩
      refine ⟨b,lo,hi,?_⟩
      intro S hs p h
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (pos.trans_le (meet S hs T ht))
      have := apAt_dvd_sub h (Finset.min'_mem S (nz S hs)) (Finset.mem_inter.mp hx).1
      have := apAt_dvd_sub hq (Finset.min'_mem T (nz T ht)) (Finset.mem_inter.mp hx).2
      omega
    exact ⟨a,le_rfl,by omega,fun S hs p h => False.elim (some ⟨S,hs,p,h⟩)⟩
  obtain ⟨b,lb,ub,res⟩ := parity
  refine ⟨b,?_⟩
  intro S hs i low high
  obtain ⟨d,p,h,le⟩ := grid S hs
  obtain ⟨x,y⟩ := cover S hs
  apply apAt_fill h (Finset.min'_mem S (nz S hs)) (Finset.max'_mem S (nz S hs))
    (by omega) (by omega)
  have := h.1
  rcases (show d=1 ∨ d=2 by omega) with rfl|rfl
  · exact one_dvd _
  have := res S hs p h
  omega

/-- Charge the omitted point only once, even in a triple intersection. -/
theorem overlap (hc : c∈Ground N) (law : Legal (Ground N) F)
    {S T : Finset ℤ} (s : S∈Avoiders F c) (t : T∈Avoiders F c) :
    S.card+T.card+1≤N+(S∩T).card := by
  have sub (X) (h : X∈Avoiders F c) : X⊆(Ground N).erase c := by
    obtain ⟨hx,miss⟩ := Finset.mem_filter.mp h
    exact fun x h => Finset.mem_erase.mpr ⟨fun eq => miss (eq ▸ h),law.1 X hx h⟩
  have cap := Finset.card_le_card (Finset.union_subset (sub S s) (sub T t))
  have g := Finset.card_erase_add_one hc
  rw [ground_card] at g
  have := Finset.card_union_add_card_inter S T
  omega

/-- Test one reference member T. Large overlaps with T alone suffice
to force a pair at distance two in the common kernel. -/
theorem kernel (hc : c∈Ground N) (law : Legal (Ground N) F)
    {D : Finset (Finset ℤ)} (sub : D⊆Avoiders F c)
    (many : 2≤D.card) {T} (t : T∈D)
    (wide : ∀ S∈D, 2*N+2≤T.card+2*S.card) :
    ∃ b : ℤ, ∀ S∈D, b∈S ∧ b+2∈S := by
  let A := (D.erase T).image fun S => S∩T
  have base := wide T t
  have nz : A.Nonempty := by
    have := Finset.card_erase_add_one t
    exact (Finset.card_pos.mp (by omega : 0<(D.erase T).card)).image _
  have data (P) (hp : P∈A) :
      IsAP P ∧ P⊆T ∧ T.card+4≤2*P.card ∧ N+3≤3*P.card := by
    obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨ne,s⟩ := Finset.mem_erase.mp hs
    have := wide S s
    have := overlap hc law (sub s) (sub t)
    exact ⟨law.2 S (Finset.mem_filter.mp (sub s)).1 T (Finset.mem_filter.mp (sub t)).1 ne,
      Finset.inter_subset_right,by omega,by omega⟩
  have grid (P) (hp : P∈A) : ∃ d p, APAt d p P ∧ d≤2 := by
    obtain ⟨ap,part,_,size⟩ := data P hp
    obtain ⟨d,p,h,mem⟩ := (isAP_iff_exists_APAt _).mp ap
    refine ⟨d,p,h,?_⟩
    have inc := part.trans (law.1 T (Finset.mem_filter.mp (sub t)).1)
    rw [StarBoundConcrete30.ground_eq_Icc] at inc
    have span := apAt_card_span h ⟨p,mem⟩ inc
    by_contra! big
    have := mul_le_mul_of_nonneg_right (by omega : (3:ℤ)≤d) (by omega : 0≤(P.card:ℤ)-1)
    omega
  have meet (P) (hp : P∈A) (Q) (hq : Q∈A) : 4≤(P∩Q).card := by
    obtain ⟨_,i,a,_⟩ := data P hp
    obtain ⟨_,j,b,_⟩ := data Q hq
    have := Finset.card_le_card (Finset.union_subset i j)
    have := Finset.card_union_add_card_inter P Q
    omega
  obtain ⟨b,key⟩ := strip (r:=4) (by omega) nz grid meet
  refine ⟨b,?_⟩
  have pair (P) (hp : P∈A) : b∈P ∧ b+2∈P := by
    simpa only [mul_zero,add_zero,mul_one] using
      And.intro (key P hp 0 (by decide) (by decide)) (key P hp 1 (by decide) (by decide))
  intro S s
  by_cases eq : S=T
  · obtain ⟨P,hp⟩ := nz
    rw [eq]
    exact ⟨(data P hp).2.1 (pair P hp).1,(data P hp).2.1 (pair P hp).2⟩
  have mem : S∩T∈A := Finset.mem_image.mpr ⟨S,Finset.mem_erase.mpr ⟨eq,s⟩,rfl⟩
  exact ⟨(Finset.mem_inter.mp (pair _ mem).1).1,(Finset.mem_inter.mp (pair _ mem).2).1⟩

/-- A set of more than half the ground (rounded up) meets both parities. -/
private theorem odd {S : Finset ℤ} (sub : S⊆Ground N) (big : N+1<2*S.card) (b : ℤ) :
    ∃ x∈S, ¬2∣x-b := by
  by_contra! even
  let f (x : ℤ) := x+1
  have dis : Disjoint S (S.image f) := by
    apply Finset.disjoint_left.mpr
    intro x hx h
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    have := even _ hx
    have := even y hy
    unfold f at *
    omega
  have inc : S∪S.image f⊆Ground (N+1) := by
    intro x hx
    apply (mem_ground _ _).mpr
    rcases Finset.mem_union.mp hx with h|h
    · have := (mem_ground _ _).mp (sub h); omega
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    have := (mem_ground _ _).mp (sub hy)
    unfold f; omega
  have a := Finset.card_le_card inc
  rw [Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _
    (show Function.Injective f by intro x y h; unfold f at h; omega),ground_card] at a
  omega

/-- The midpoint class shares an adjacent pair. In every other member
a point of the opposite parity is private even against that class. -/
theorem exterior {D : Finset (Finset ℤ)} {k : ℕ} (hc : c∈Ground N)
    (law : Legal (Ground N) F) (sub : D⊆Avoiders F c)
    (size : 2*N+2≤3*k) (fit : k≤N)
    (big : ∀ S∈D, k≤S.card) (bad : ∀ S∈D, ¬IsAP S) : D.card+k≤N := by
  have mem (S) (s : S∈D) : S∈F := (Finset.mem_filter.mp (sub s)).1
  have inc (S) (s : S∈D) : S⊆(Ground N).erase c := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun eq => (Finset.mem_filter.mp (sub s)).2 (eq ▸ hx),
      law.1 S (mem S s) hx⟩
  have cap := Finset.card_erase_add_one hc
  rw [ground_card] at cap
  by_cases ne : D.Nonempty
  swap
  · rwa [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.card_empty,zero_add]
  obtain ⟨T,t⟩ := ne
  by_cases many : 2≤D.card
  swap
  · have := big T t
    have := Finset.card_le_card (inc T t)
    omega
  obtain ⟨b,key⟩ := kernel hc law sub many t (fun S s => by
    have := big T t; have := big S s; omega)
  let M := D.filter fun S => b+1∈S
  obtain ⟨J,mj,jd,bound⟩ : ∃ J : Finset (Finset ℤ), M⊆J ∧ J⊆D ∧
      J.card+k≤(J.biUnion id).card+1 := by
    by_cases h : M.Nonempty
    · obtain ⟨U,u⟩ := h
      have md : M⊆D := Finset.filter_subset _ _
      refine ⟨M,Finset.Subset.refl _,md,?_⟩
      have leg : Legal (M.biUnion id) M :=
        ⟨fun S s => Finset.subset_biUnion_of_mem id s,
          fun S s V v => law.2 S (mem _ (md s)) V (mem _ (md v))⟩
      exact (Nat.add_le_add_left (big U (md u)) _).trans (GradeDense.exterior
        leg (fun S s => bad S (md s)) (u:=b)
        (fun S s => ⟨(key S (md s)).1,(Finset.mem_filter.mp s).2⟩) u)
    refine ⟨{T},by simp [Finset.not_nonempty_iff_eq_empty.mp h],Finset.singleton_subset_iff.mpr t,?_⟩
    simpa [add_comm] using Nat.add_le_add_right (big T t) 1
  let V := D \ J
  have alone (S) (hs : S∈V) : ∃ x∈S, ∀ U∈D, U≠S → x∉U := by
    obtain ⟨s,out⟩ := Finset.mem_sdiff.mp hs
    have miss : b+1∉S := fun h => out (mj (Finset.mem_filter.mpr ⟨s,h⟩))
    obtain ⟨x,hx,par⟩ := odd (law.1 S (mem S s)) (by have := big S s; omega) b
    refine ⟨x,hx,?_⟩
    intro U u neq hu
    obtain ⟨d,p,ap,_⟩ := (isAP_iff_exists_APAt _).mp
      (law.2 S (mem S s) U (mem U u) neq.symm)
    have l := Finset.mem_inter.mpr ⟨(key S s).1,(key U u).1⟩
    have r := Finset.mem_inter.mpr ⟨(key S s).2,(key U u).2⟩
    have div : d∣2 := by simpa using apAt_dvd_sub ap l r
    have := Int.le_of_dvd (by decide : (0:ℤ)<2) div
    have := ap.1
    have eq : d=1 := by
      by_contra h
      exact par (by rw [←show d=2 by omega]; exact apAt_dvd_sub ap l (Finset.mem_inter.mpr ⟨hx,hu⟩))
    subst d
    exact miss (Finset.mem_inter.mp (apAt_fill ap l r (by omega) (by omega) (one_dvd _))).1
  choose f hf using alone
  let W := (Ground N).erase c \ J.biUnion id
  have inW (S) (s : S∈V) : f S s∈W := by
    obtain ⟨h,o⟩ := Finset.mem_sdiff.mp s
    refine Finset.mem_sdiff.mpr ⟨inc _ h (hf S s).1,?_⟩
    intro hit
    obtain ⟨U,u,x⟩ := Finset.mem_biUnion.mp hit
    exact (hf S s).2 U (jd u) (fun e => o (e ▸ u)) x
  have pay : V.card≤W.card := by
    apply Finset.card_le_card_of_injective (f:=fun S : V =>
      (⟨f S.val S.property,inW S.val S.property⟩ : ↥W))
    intro S U eq
    apply Subtype.ext
    by_contra neq
    apply (hf S.val S.property).2 U.val (Finset.mem_sdiff.mp U.property).1 (Ne.symm neq)
    rw [show f S.val S.property=f U.val U.property from congrArg (fun x => x.val) eq]
    exact (hf U.val U.property).1
  have room : J.biUnion id⊆(Ground N).erase c :=
    Finset.biUnion_subset.mpr (fun S s => inc _ (jd s))
  have := Finset.card_sdiff_add_card_eq_card room
  have := Finset.card_sdiff_add_card_eq_card jd
  unfold V W at pay
  omega

end
end JSP233.GradeSmall
