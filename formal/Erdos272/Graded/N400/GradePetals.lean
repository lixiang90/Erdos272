module

public import Erdos272.Graded.N400.GradeTariff
public import Erdos272.Graded.N400.GradeRows

@[expose] public section
namespace JSP233.GradeBlock
open StarCompletion GradeWindow GradeMass GradePacking
open FirstSparseCut20258 PrivatePairExistence SourceBridge208 Density41 SparseSmall39
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000

variable {N m s d : ℕ} {F A : Finset (Finset ℤ)} {c x y : ℤ} {P Q T J K : Finset ℤ}

variable {high : ℕ}

private theorem erased (hi : N≤720) (law : Legal (Ground N) F) (cut : Cut N F m c T)
    (least : ∀ S∈F,m-1≤S.card) (four : 4≤m) (mn : m≤N)
    (sub : A⊆CrookedMembers F) (root : ∀ S∈A,c∈S) (size : ∀ S∈A,S.card=m-1)
    (many : N<A.card) (hp : P∈A) (hq : Q∈A) :
    mass F≤rows N 1 m+joint N (m-2) (m-2) (m-2) ((P∩Q).card-1) := by
  have inc := sub.trans (show CrookedMembers F⊆F from Finset.filter_subset _ _)
  have good (S) (hs : S∈F) := meets_of_mem law hs (Finset.card_pos.mp (by have := least S hs; omega))
  let D := Avoiders F c
  have subD : D⊆F := Finset.filter_subset _ _
  have leg : Legal (Ground N) D :=
    ⟨fun S h => law.1 S (subD h),fun S h V v => law.2 S (subD h) V (subD v)⟩
  have hit (V) (hv : V∈A) : meets D (V.erase c) := by
    intro S hs
    obtain ⟨y,hy⟩ := good V (inc hv) S (subD hs)
    obtain ⟨i,j⟩ := Finset.mem_inter.mp hy
    exact ⟨y,Finset.mem_inter.mpr ⟨i,Finset.mem_erase.mpr
      ⟨by rintro rfl; exact (Finset.mem_filter.mp hs).2 i,j⟩⟩⟩
  have er (V) (hv : V∈A) : V.erase c⊆Ground N := (Finset.erase_subset ..).trans (law.1 V (inc hv))
  have small (V) (hv : V∈A) : (V.erase c).card≤m-2 := by
    rw [Finset.card_erase_of_mem (root V hv),size V hv]
    omega
  have paid : mass F≤rows N 1 m+mass D := by
    let f := fun S => min 5 (Defect S)
    have ht := (actual_sparse_membership.mp cut.omitter).1
    have cost := ShortPanel.sharp_five law (Finset.filter_subset (fun S => c∈S) F)
      hi (law.1 _ ht) cut.misses (fun _ hs => (Finset.mem_filter.mp hs).2)
      (fun _ hs => good T ht _ (Finset.mem_filter.mp hs).1) cut.size.le
    change (∑ S∈F,f S)≤_
    rw [←Finset.sum_filter_add_sum_filter_not F (fun S => c∈S) f]
    apply Nat.add_le_add _ le_rfl
    simpa only [rows, Nat.choose_eq_zero_of_lt (by decide : 1<2),Nat.zero_mul,Nat.one_mul,
      Nat.sub_zero] using cost
  refine paid.trans (Nat.add_le_add le_rfl ?_)
  have eq : (P.erase c∩Q.erase c).card=(P∩Q).card-1 := by
    rw [show P.erase c∩Q.erase c=(P∩Q).erase c by ext; simp; tauto,
      Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨root P hp,root Q hq⟩)]
  rw [←eq]
  apply split_pair hi leg (er P hp) (er Q hq) (hit P hp) (hit Q hq)
    (small P hp) (small Q hq) (by omega)
  intro z hz
  obtain ⟨V,hv,out⟩ : ∃ V∈A,z∉V := by
    by_contra! no
    have h := skip law sub root (Finset.mem_erase.mp (Finset.mem_inter.mp hz).1).1
    rw [Finset.filter_true_of_mem no] at h
    omega
  exact ⟨_,er V hv,fun e => out (Finset.mem_erase.mp e).2,small V hv,hit V hv⟩

theorem proper (law : Legal (Ground N) F) (hp : P∈CrookedMembers F)
    (hq : Q∈CrookedMembers F) (ne : P≠Q) : (P∩Q).card<P.card := by
  obtain ⟨p,bad⟩ := Finset.mem_filter.mp hp
  have ap := law.2 P p Q (Finset.mem_filter.mp hq).1 ne
  exact Finset.card_lt_card ⟨Finset.inter_subset_left,fun h =>
    bad ((Finset.Subset.antisymm Finset.inter_subset_left h) ▸ ap)⟩

/-- A first large pair gives a core. Delete two rows and avoid a third
point of that core when finding the second pair. Both cores contain c. -/
private theorem twice (lo : 647≤N) (hi : N≤696) (atCut : m=16 ∨ m=18)
    (law : Legal (Ground N) F) (cut : Cut N F m c T) (sub : A⊆CrookedMembers F)
    (root : ∀ S∈A,c∈S) (size : ∀ S∈A,S.card=m-1) (many : 5*N<A.card)
    (all : ∀ S∈A, ∀ U∈A, S≠U → 4≤(S∩U).card → (S∩U).card=m-2) :
    mass F≤(dense m).atN N := by
  have thresh : threshold N m (m-1) 4≤3*N := by
    rcases atCut with rfl|rfl <;> norm_num [threshold,kept] <;> omega
  have len : kept 4<m-1 := by norm_num [kept]; omega
  obtain ⟨S,hs,U,hu,_,_,ne,big⟩ := large_pair law cut sub root (.inl rfl) len
    (fun V h => (size V h).ge) (show c+1≠c by omega) (by omega)
  let J := S∩U
  have sz : J.card=m-2 := all S hs U hu ne big
  have cj : c∈J := Finset.mem_inter.mpr ⟨root S hs,root U hu⟩
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<(J.erase c).card by rw [Finset.card_erase_of_mem cj]; omega)
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0<((J.erase c).erase x).card by
    rw [Finset.card_erase_of_mem hx,Finset.card_erase_of_mem cj]; omega)
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0<(((J.erase c).erase x).erase y).card by
    rw [Finset.card_erase_of_mem hy,Finset.card_erase_of_mem hx,Finset.card_erase_of_mem cj]; omega)
  let B := A.filter fun V => x∉V
  let D := B.filter fun V => y∉V
  have ba : B⊆A := Finset.filter_subset _ _
  have da : D⊆A := (Finset.filter_subset _ _).trans ba
  simp only [Finset.mem_erase] at hx hy hz
  have large : 3*N<D.card := by
    have p := skip law sub root hx.1
    have q := skip law (ba.trans sub) (fun V h => root V (ba h)) hy.2.1
    have a : (A.filter fun V => x∈V).card+B.card=A.card := Finset.card_filter_add_card_filter_not _
    have b : (B.filter fun V => y∈V).card+D.card=B.card := Finset.card_filter_add_card_filter_not _
    omega
  obtain ⟨W,hw,Y,hy',out,_,neq,big'⟩ := large_pair law cut (da.trans sub)
    (fun V h => root V (da h)) (.inl rfl) len (fun V h => (size V (da h)).ge)
    hz.2.2.1 (thresh.trans_lt large)
  let K := W∩Y
  have sk : K.card=m-2 := all W (da hw) Y (da hy') neq big'
  have cp := Finset.mem_inter.mpr ⟨root W (da hw),root Y (da hy')⟩
  have jpos : 1≤(J∩K).card := Finset.card_pos.mpr ⟨_,Finset.mem_inter.mpr ⟨cj,cp⟩⟩
  have small : (J∩K).card≤m-5 := by
    obtain ⟨b,noY⟩ := Finset.mem_filter.mp hw
    have noX := (Finset.mem_filter.mp b).2
    have incl : J∩K⊆((J.erase x).erase y).erase z := by
      intro a h
      obtain ⟨j,k⟩ := Finset.mem_inter.mp h
      have w := (Finset.mem_inter.mp k).1
      simp only [Finset.mem_erase]
      exact ⟨by rintro rfl; exact out w,by rintro rfl; exact noY w,by rintro rfl; exact noX w,j⟩
    have h := Finset.card_le_card incl
    rw [Finset.card_erase_of_mem (by simp [hz] : z∈(J.erase x).erase y),
      Finset.card_erase_of_mem (by simp [hy] : y∈J.erase x),Finset.card_erase_of_mem hx.2] at h
    omega
  have cover (V) (v : V∈A) (R) (r : R∈A) (eq : (V∩R).card=m-2) :
      Cover N F (V∩R) (rows N 1 1) :=
    shared (by omega) law (Finset.mem_filter.mp (sub v)).1 (Finset.mem_filter.mp (sub r)).1
      (Finset.card_pos.mp (by rw [size _ v]; omega)) (Finset.card_pos.mp (by rw [size _ r]; omega))
      (by rw [size _ v]; omega) (by rw [size _ r]; omega) (by omega)
  exact (combine (by omega) law cut (cover S hs U hu sz) (cover W (da hw) Y (da hy') sk)
    sz.le sk.le (by omega)).trans ((rates lo atCut jpos (by omega)).two small)

/-- Uniform descent on the number of crooked members strictly below m. -/
theorem reduce (lo : 647≤N) (hi : N≤696) (atCut : m=16 ∨ m=18) (top : N≤high)
    (law : Legal (Ground N) F) (bad : B N<F.card) (cut : Cut N F m c T)
    (least : ∀ S∈F,m-1≤S.card)
    (first : Pass m (m-1) m high (crowded m)) (next : Pass m (m-1) m high (sparse m)) :
    (before F m).card≤m ∧ (rigid m).atN N<mass F := by
  let A := before F m
  have sub : A⊆CrookedMembers F := Finset.filter_subset _ _
  have inc := sub.trans (show CrookedMembers F⊆F from Finset.filter_subset _ _)
  have size (S) (h : S∈A) : S.card=m-1 := by
    have := least S (inc h)
    have := (Finset.mem_filter.mp h).2
    omega
  have root (S) (hs : S∈A) : c∈S := by
    obtain ⟨hf,b⟩ := Finset.mem_filter.mp (sub hs)
    by_contra out
    have := cut.minimum S (actual_sparse_membership.mpr ⟨hf,b,by have := cut.sparse; have := size S hs; omega⟩) out
    have := size S hs
    omega
  have usual : A.card≤DegreeBudget N m := by
    have cap := MixedOmitter20258.actual_degree law (actual_sparse_membership.mp cut.omitter).1 cut.misses
    rw [cut.size] at cap
    exact (Finset.card_le_card (show A⊆RootPart (CrookedMembers F) c from
      fun S h => Finset.mem_filter.mpr ⟨sub h,root S h⟩)).trans cap
  have z : (dense m).atN N<mass F := by
    by_contra! h
    exact first lo top law bad least _ List.mem_cons_self ⟨h,usual,usual⟩
  have f : A.card≤5*N := by
    by_contra! many
    apply z.not_ge
    apply twice lo hi atCut law cut sub root size many
    intro S hs U hu ne big
    have lt := proper law (sub hs) (sub hu) ne
    rw [size S hs] at lt
    by_contra no
    exact z.not_ge ((erased (by omega) law cut least (by omega) (by omega) sub root size
      (by omega) hs hu).trans ((rates lo atCut (by omega) (by omega)).big big (by omega)))
  have b : (middle m).atN N<mass F := by
    by_contra! h
    exact first lo top law bad least _ (List.mem_cons_of_mem _ List.mem_cons_self) ⟨h,f,f⟩
  have few : A.card≤N := by
    by_contra! many
    obtain ⟨S,hs,U,hu,two,small,ne⟩ := GradeRank.pair (r:=m-1) (by omega) law sub
      (fun S h => (size S h).le) many (by omega)
    exact b.not_ge ((erased (by omega) law cut least (by omega) (by omega) sub root size
      many hs hu).trans ((rates lo atCut (by omega) (by omega)).mid two (by omega)))
  have h : (light m).atN N<mass F := by
    by_contra! e
    exact next lo top law bad least _ List.mem_cons_self ⟨e,few,few⟩
  have cap : A.card≤m := by
    by_contra! many
    obtain ⟨S,hs,U,hu,ne⟩ := Finset.one_lt_card.mp (show 1<A.card by omega)
    apply many.not_ge
    apply row_cap (s:=1) law cut inc (fun V v => (size V v).le.trans (by omega))
      (law.1 S (inc hs) (root S hs)) root _ ⟨S,hs,U,hu,ne,Finset.card_pos.mpr
        ⟨c,Finset.mem_inter.mpr ⟨root S hs,root U hu⟩⟩⟩
    intro V v W w diff pos
    have a := size V v
    have d := size W w
    have lt := proper law (sub v) (sub w) diff
    have eq : (V∩W).card=m-2 := by
      by_contra no
      have upper := overlap (by omega) law cut (inc v) (inc w) ⟨c,root V v⟩ ⟨c,root W w⟩
      rw [a,d] at upper
      exact h.not_ge (upper.trans ((rates lo atCut pos (by omega)).low (by omega)))
    have cov : Cover N F (V∩W) (rows N 1 1) :=
      shared (by omega) law (inc v) (inc w) ⟨c,root V v⟩ ⟨c,root W w⟩
        (by omega) (by omega) (by omega)
    apply locked (by omega) law cut cov
    intro k p s
    rw [eq]
    exact lt_of_le_of_lt ((rates lo atCut p (by omega)).short (by omega)) h
  refine ⟨cap,?_⟩
  by_contra! e
  exact next lo top law bad least _ (List.mem_cons_of_mem _ List.mem_cons_self) ⟨e,cap,cap⟩

end JSP233.GradeBlock
