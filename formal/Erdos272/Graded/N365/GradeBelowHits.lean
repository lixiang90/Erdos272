module

public import Erdos272.Graded.N365.GradeBelowBranch
public import Erdos272.Graded.N400.GradeRows

@[expose] public section
namespace JSP233.GradeBelow
open StarCompletion PrivatePairExistence SparseSmall39 AnchorCompletion38
open GradeWindow GradeMass GradeBlock FirstSparseCut20258
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {N m j k : ℕ} {F A : Finset (Finset ℤ)} {x c : ℤ} {P Q V J T Ω : Finset ℤ}

/-- The transversal may have lost points already. Neither the new ground
nor the transversal needs to be a member of the original family. -/
theorem row (law : Legal Ω A) (bad : ∀ S∈A, ¬IsAP S)
    (inc : Q⊆Ω) (out : x∉Q) (root : ∀ S∈A,x∈S) (hit : meets A Q) :
    A.card≤DegreeBudget Ω.card Q.card := by
  have maps (S) (hs : S∈A) : Hit Q S∈Q := (Finset.mem_inter.mp (hit_spec (hit S hs)).1).2
  rw [Finset.card_eq_sum_card_fiberwise maps, DegreeBudget,
    ←sum_earlier_function Q (fun i => Ω.card-i-2)]
  apply Finset.sum_le_sum
  intro y hy
  let C := A.filter fun S => Hit Q S=y
  have sub : C⊆A := Finset.filter_subset _ _
  change C.card≤_
  rcases C.eq_empty_or_nonempty with nil|pos
  · simp [nil]
  have legal : Legal (Ω\Earlier Q y) C := by
    refine ⟨?_,fun S hs U hu => law.2 S (sub hs) U (sub hu)⟩
    intro S hs z hz
    refine Finset.mem_sdiff.mpr ⟨law.1 S (sub hs) hz,fun past => ?_⟩
    obtain ⟨mem,lt⟩ := Finset.mem_filter.mp past
    have le := (hit_spec (hit S (sub hs))).2 z (Finset.mem_inter.mpr ⟨hz,mem⟩)
    rw [(Finset.mem_filter.mp hs).2] at le
    exact lt.not_ge le
  have right (S) (hs : S∈C) : y∈S := by
    rw [←(Finset.mem_filter.mp hs).2]
    exact (Finset.mem_inter.mp (hit_spec (hit S (sub hs))).1).1
  have bound := actual_two_point_crooked_ground_capacity _ C x y
    (by rintro rfl; exact out hy) pos legal (fun S hs => bad S (sub hs))
    (fun S hs => root S (sub hs)) right
  have := Finset.card_sdiff_add_card_eq_card (show Earlier Q y⊆Ω from (Finset.filter_subset _ _).trans inc)
  omega

def rest (n p q j : ℕ) := (p-j)*DegreeBudget (n-j) (q-j)

/-- Split two transversal constraints at their common part. Off the
intersection erase it from the ground and order hits in the second set. -/
theorem off (law : Legal (Ground N) F) (sub : A⊆CrookedMembers F)
    (i : P⊆Ground N) (u : Q⊆Ground N) (left : meets A P) (right : meets A Q)
    {p q : ℕ} (ps : P.card≤p) (qs : Q.card≤q) (eq : (P∩Q).card=j) :
    A.card ≤ (A.filter fun S => (S∩(P∩Q)).Nonempty).card+rest N p q j := by
  let D := A.filter fun S => ¬(S∩(P∩Q)).Nonempty
  have part : (A.filter fun S => (S∩(P∩Q)).Nonempty).card+D.card=A.card :=
    Finset.card_filter_add_card_filter_not _
  have inc : D⊆A := Finset.filter_subset _ _
  have avoids {S} (hs : S∈D) {z} (hz : z∈S) : z∉P∩Q :=
    fun h => (Finset.mem_filter.mp hs).2 ⟨z,Finset.mem_inter.mpr ⟨hz,h⟩⟩
  have hits : meets D (P\Q) := by
    intro S hs
    obtain ⟨z,hz⟩ := left S (inc hs)
    obtain ⟨a,b⟩ := Finset.mem_inter.mp hz
    exact ⟨z,Finset.mem_inter.mpr ⟨a,Finset.mem_sdiff.mpr ⟨b,fun v =>
      avoids hs a (Finset.mem_inter.mpr ⟨b,v⟩)⟩⟩⟩
  have card : (Ground N\(P∩Q)).card=N-j := by
    rw [Finset.card_sdiff_of_subset (Finset.inter_subset_left.trans i),ground_card,eq]
  have count (z) (hz : z∈P\Q) : (D.filter fun S => z∈S).card≤DegreeBudget (N-j) (Q\P).card := by
    let B := D.filter fun S => z∈S
    have a : B⊆D := Finset.filter_subset _ _
    have f : B⊆F := a.trans (inc.trans (sub.trans (Finset.filter_subset _ _)))
    have leg : Legal (Ground N\(P∩Q)) B := ⟨fun S hs _ hv =>
      Finset.mem_sdiff.mpr ⟨law.1 S (f hs) hv,avoids (a hs) hv⟩,
      fun S hs U hu => law.2 S (f hs) U (f hu)⟩
    rw [←card]
    apply row (x:=z) leg (fun _ hs => (Finset.mem_filter.mp (sub (inc (a hs)))).2)
      _ (fun e => (Finset.mem_sdiff.mp hz).2 (Finset.mem_sdiff.mp e).1)
      (fun _ hs => (Finset.mem_filter.mp hs).2)
    · intro S hs
      obtain ⟨v,hv⟩ := right S (inc (a hs))
      obtain ⟨b,g⟩ := Finset.mem_inter.mp hv
      exact ⟨v,Finset.mem_inter.mpr ⟨b,Finset.mem_sdiff.mpr ⟨g,fun h =>
        avoids (a hs) b (Finset.mem_inter.mpr ⟨h,g⟩)⟩⟩⟩
    · intro y hy
      obtain ⟨b,g⟩ := Finset.mem_sdiff.mp hy
      exact Finset.mem_sdiff.mpr ⟨u b,fun h => g (Finset.mem_inter.mp h).1⟩
  have r := Finset.card_sdiff_add_card_inter P Q
  have t := Finset.card_sdiff_add_card_inter Q P
  rw [Finset.inter_comm Q P] at t
  rw [←part]
  exact Nat.add_le_add_left ((by_rows hits count).trans
    (Nat.mul_le_mul (by omega : (P\Q).card≤p-j)
      (degreeBudget_mono _ (by omega : (Q\P).card≤q-j)))) _

/-- The third member meets some but not all of the shared points.
Apply the two-transversal estimate again just to the members hitting J. -/
theorem three (law : Legal (Ground N) F) (cut : Cut N F m c T)
    (hp : P∈F) (hq : Q∈F) (hv : V∈F)
    (p : P.card≤m) (q : Q.card≤m) (v : V.card≤m)
    (eq : (P∩Q).card=j) (ek : ((P∩Q)∩V).card=k) (pos : 1≤k) :
    (CrookedMembers F).card≤k*DegreeBudget N m+rest N j m k+rest N m m j := by
  let H := CrookedMembers F
  let J := P∩Q
  let C := H.filter fun S => (S∩J).Nonempty
  have inc : C⊆H := Finset.filter_subset _ _
  have sub : H⊆F := Finset.filter_subset _ _
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<(J∩V).card by rw [ek]; omega)
  obtain ⟨a,b⟩ := Finset.mem_inter.mp hx
  have first := off (A:=H) law (Finset.Subset.refl _) (law.1 P hp) (law.1 Q hq)
    (fun S hs => meets_of_mem law hp ⟨x,(Finset.mem_inter.mp a).1⟩ S (sub hs))
    (fun S hs => meets_of_mem law hq ⟨x,(Finset.mem_inter.mp a).2⟩ S (sub hs)) p q eq
  have ji : J⊆Ground N := Finset.inter_subset_left.trans (law.1 P hp)
  have second := off (A:=C) law inc ji (law.1 V hv)
    (fun S hs => (Finset.mem_filter.mp hs).2)
    (fun S hs => meets_of_mem law hv ⟨x,b⟩ S (sub (inc hs))) eq.le v ek
  let R := C.filter fun S => (S∩(J∩V)).Nonempty
  have cap : R.card≤(J∩V).card*DegreeBudget N m := by
    apply by_rows (fun S hs => (Finset.mem_filter.mp hs).2)
    intro z hz
    obtain ⟨U,hu,out,sm⟩ := cut.crooked z (ji (Finset.mem_inter.mp hz).1)
    have r : R⊆H := (Finset.filter_subset _ _).trans inc
    exact (Finset.card_le_card (Finset.filter_subset_filter _ r)).trans
      ((MixedOmitter20258.actual_degree law (sub hu) out).trans (degreeBudget_mono N sm))
  rw [show (J∩V).card=k from ek] at cap
  exact first.trans (Nat.add_le_add_right (second.trans (Nat.add_le_add_right cap _)) _)

/-- If short crooked members are numerous, a point x of T lies in
more than N of them. The rank bound supplies an intersection J through x.
A second fixed point of J cannot survive in this entire row. -/
theorem dense (lo : 1≤N) (law : Legal (Ground N) F) (cut : Cut N F m c T)
    (big : 4≤m) (many : m*N<(before F (m+1)).card) :
    ∃ j k, 2≤j ∧ j≤m-2 ∧ 1≤k ∧ k<j ∧
      (CrookedMembers F).card≤k*DegreeBudget N m+rest N j m k+rest N m m j := by
  let A := before F (m+1)
  have inc : A⊆CrookedMembers F := Finset.filter_subset _ _
  have sub : A⊆F := inc.trans (Finset.filter_subset _ _)
  have sz (S) (hs : S∈A) : S.card≤m := Nat.le_of_lt_succ (Finset.mem_filter.mp hs).2
  have hit : meets A T := fun S hs => meets_of_mem law
    (Density41.actual_sparse_membership.mp cut.omitter).1
    (Finset.card_pos.mp (by rw [cut.size]; omega)) S (sub hs)
  have high : ∃ z∈T,N<(A.filter fun S => z∈S).card := by
    by_contra! no
    have := by_rows hit no
    rw [cut.size] at this
    exact many.not_ge this
  obtain ⟨z,hz,high⟩ := high
  let D := A.filter fun S => z∈S
  have a : D⊆A := Finset.filter_subset _ _
  have b : D⊆F := a.trans sub
  have through (S) (hs : S∈D) : z∈S := (Finset.mem_filter.mp hs).2
  obtain ⟨U,hu,W,hw,left,right,_⟩ := GradeRank.pair big law (a.trans inc)
    (fun _ h => sz _ (a h)) high lo
  have point : z∈U∩W := Finset.mem_inter.mpr ⟨through U hu,through W hw⟩
  obtain ⟨y,hy,diff⟩ := Finset.exists_mem_ne (show 1<(U∩W).card by omega) z
  have missing : ∃ V∈D,y∉V := by
    by_contra! no
    have two := actual_two_point_crooked_ground_capacity (Ground N) D y z diff ⟨U,hu⟩
      ⟨fun S hs => law.1 S (b hs),fun S hs V hv => law.2 S (b hs) V (b hv)⟩
      (fun _ h => (Finset.mem_filter.mp (inc (a h))).2) no through
    rw [ground_card] at two
    exact high.not_ge (le_trans (Nat.le_add_right _ 2) two)
  obtain ⟨V,hv,miss⟩ := missing
  have pos := Finset.card_pos.mpr (show ((U∩W)∩V).Nonempty from
    ⟨z,Finset.mem_inter.mpr ⟨point,through V hv⟩⟩)
  have proper : (U∩W)∩V ⊂ U∩W :=
    ⟨Finset.inter_subset_left,fun all => miss (Finset.mem_inter.mp (all hy)).2⟩
  exact ⟨_,_,left,right,pos,Finset.card_lt_card proper,
    three law cut (b hu) (b hw) (b hv) (sz U (a hu)) (sz W (a hw)) (sz V (a hv)) rfl rfl pos⟩

end JSP233.GradeBelow
