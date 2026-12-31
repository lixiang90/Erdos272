module

public import Erdos272.Graded.N400.GradePair
import all Erdos272.Graded.N400.GradePair
import all Erdos272.Certificates.N699.CenterGrid

@[expose] public section
namespace JSP233.GradeShared
open StarCompletion PrivatePairExistence APGeometry APShadowCapacity16858 IntrinsicTriples208
open APClasses88404 APClassFrame88404 ResidueCapacity20258 ResidueJoint20258
open ProgressionLengths20258 ProgressionPartition20258 StrideQuotients20258
open FirstSparseCut20258 AnchorCompletion38 CenterFill
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000

/-- Two prescribed points, their positions and the length determine an AP. -/
private theorem progressions {d t : ℕ} {A : Finset (Finset ℤ)} {x y : ℤ}
    (lt : x<y) (data : ∀ S∈A, IsAP S ∧ x∈S ∧ y∈S ∧ t≤S.card ∧ S.card≤d) :
    A.card≤d.choose 2*(d+1-t) := by
  let code (j i s : ℕ) := (Finset.range s).image fun k : ℕ =>
    x+(y-x)/((j:ℤ)-i)*((k:ℤ)-i)
  let row (j) := (Finset.range j).biUnion fun i => (Finset.Icc t d).image (code j i)
  have cover : A⊆(Finset.range d).biUnion row := by
    intro S hs
    obtain ⟨ap,hx,hy,a,b⟩ := data S hs
    obtain ⟨r,p,step,_⟩ := (isAP_iff_exists_APAt S).mp ap
    have eq := apAt_eq_range step (show S.Nonempty from ⟨x,hx⟩)
    have xm := eq.subset hx
    have ym := eq.subset hy
    obtain ⟨i,_,xi⟩ := Finset.mem_image.mp xm
    obtain ⟨j,hj,yj⟩ := Finset.mem_image.mp ym
    have ij : (i:ℤ)<j := by apply lt_of_mul_lt_mul_left _ step.1.le; omega
    have div : (y-x)/((j:ℤ)-i)=r := by
      rw [show y-x=r*((j:ℤ)-i) by rw [mul_sub]; omega]
      exact Int.mul_ediv_cancel _ (by omega)
    apply Finset.mem_biUnion.mpr
    refine ⟨j,Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans_le b),
      Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr (by omega),
      Finset.mem_image.mpr ⟨S.card,Finset.mem_Icc.mpr ⟨a,b⟩,?_⟩⟩⟩
    apply Eq.trans _ eq.symm
    apply Finset.image_congr
    intro k _
    simp only [div,mul_sub]
    omega
  have pay (j : ℕ) : (row j).card≤j*(d+1-t) := by
    apply Finset.card_biUnion_le.trans
    simpa only [Finset.sum_const,smul_eq_mul,Finset.card_range] using
      (Finset.sum_le_sum (s:=Finset.range j) (fun i _ =>
        (show ((Finset.Icc t d).image (code j i)).card≤d+1-t from
          Finset.card_image_le.trans_eq (Nat.card_Icc _ _))))
  apply (Finset.card_le_card cover).trans (Finset.card_biUnion_le.trans _)
  have h := Finset.sum_le_sum (s:=Finset.range d) (fun j _ => pay j)
  rwa [←Finset.sum_mul,Finset.sum_range_id,←Nat.choose_two_right] at h

private theorem small_count {N d t : ℕ} {F : Finset (Finset ℤ)} {x y : ℤ}
    (law : Legal (Ground N) F) (len : 3≤t) (least : ∀ S∈F, t≤S.card)
    (ne : x≠y) (both : ∀ S∈F, 3≤S.card → S.card≤d → x∈S ∧ y∈S) :
    (F.filter fun S => S.card≤d).card≤N+d.choose 2*(d+1-t) := by
    let D := F.filter fun S => S.card≤d
    change D.card≤N+d.choose 2*(d+1-t)
    have keys (S) (hs : S∈D) := both S (Finset.mem_filter.mp hs).1
      (len.trans (least S (Finset.mem_filter.mp hs).1)) (Finset.mem_filter.mp hs).2
    have ap : (D.filter IsAP).card≤d.choose 2*(d+1-t) := by
      rcases lt_or_gt_of_ne ne with l|g
      · apply progressions l
        intro S hs
        obtain ⟨mem,p⟩ := Finset.mem_filter.mp hs
        exact ⟨p,(keys S mem).1,(keys S mem).2,least S (Finset.mem_filter.mp mem).1,
          (Finset.mem_filter.mp mem).2⟩
      apply progressions g
      intro S hs
      obtain ⟨mem,p⟩ := Finset.mem_filter.mp hs
      exact ⟨p,(keys S mem).2,(keys S mem).1,least S (Finset.mem_filter.mp mem).1,
        (Finset.mem_filter.mp mem).2⟩
    have cr : (CrookedMembers D).card≤N := by
      let A := CrookedMembers D
      by_cases nz : A.Nonempty
      · have sub : A⊆F := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
        have cap := actual_two_point_crooked_ground_capacity (Ground N) A x y ne nz
          ⟨fun S hs => law.1 S (sub hs),fun S hs T ht => law.2 S (sub hs) T (sub ht)⟩
          (fun S hs => (Finset.mem_filter.mp hs).2)
          (fun S hs => (keys S (Finset.mem_filter.mp hs).1).1)
          (fun S hs => (keys S (Finset.mem_filter.mp hs).1).2)
        rw [ground_card] at cap
        change A.card≤N
        omega
      change A.card≤N
      rw [Finset.not_nonempty_iff_eq_empty.mp nz,Finset.card_empty]; omega
    have split : (D.filter IsAP).card+(CrookedMembers D).card=D.card :=
      Finset.card_filter_add_card_filter_not _
    omega

private theorem settle {a b g d f h p q r s u v : ℕ}
    (size : a+b+d=f) (short : d≤s) (aps : a≤p+1+q)
    (cap : 6000000*(h*p+r)≤u+6000000*0*v)
    (charge : h*b≤r+g) (limit : u+6000000*h*(1+q)+6000000*(g+h*s)≤6000000*h*(f-1))
    (pos : 0<h) (nonempty : 0<f) : False := by
  have scaled := Nat.mul_le_mul_left (6000000*h) (Nat.add_le_add (Nat.add_le_add aps
    (le_refl b)) short)
  rw [size] at scaled
  have paid := Nat.mul_le_mul_left 6000000 charge
  have excess := Nat.mul_lt_mul_of_pos_left (show f-1<f by omega) (show 0<6000000*h by omega)
  simp only [Nat.mul_add,←Nat.mul_assoc,Nat.mul_one,Nat.mul_zero,Nat.zero_mul,Nat.add_zero]
    at scaled paid cap limit excess
  omega

/-- Remove a short prefix through two points, then use the higher length
threshold for both the AP shadow and the crooked triples. -/
theorem bound {N m t d h : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    (lo : 400≤N) (hi : N≤698) (law : Legal (Ground N) F)
    (cut : Cut N F m c T) (len : 3≤t) (top : t≤d) (small : d<549)
    (least : ∀ S∈F, t≤S.card) (hit : ∃ S∈F, S.card≤t)
    (key : ∃ x y : ℤ, x≠y ∧ ∀ S∈F, 3≤S.card → S.card≤d → x∈S ∧ y∈S)
    (rate : (N+1)/2≤h)
    (ok : fits N N d h 0 ((h-GradeWeight.price (d+1))*GradeWeight.single N m t+
      h*(N+d.choose 2*(d+1-t)))) : F.card≤B N := by
  by_contra! bad
  obtain ⟨x,y,ne,both⟩ := key
  let D := F.filter fun S => S.card≤d
  let G := F.filter fun S => ¬S.card≤d
  have short := small_count (d:=d) law len least ne both
  change D.card≤N+d.choose 2*(d+1-t) at short
  obtain ⟨P,hp,hP⟩ := hit
  have count := GradeWeight.limit lo law bad cut hp
  rw [le_antisymm hP (least P hp)] at count
  let H := CrookedMembers G
  have sub : G⊆F := Finset.filter_subset _ _
  have legal : Legal (Ground N) G :=
    ⟨fun S hs => law.1 S (sub hs),fun S hs U hu => law.2 S (sub hs) U (sub hu)⟩
  have long {S} (hs : S∈G) : d<S.card := lt_of_not_ge (Finset.mem_filter.mp hs).2
  have each (S) (hs : S∈H) :
      h≤(Pool S).card+(h-GradeWeight.price (d+1)) := by
    obtain ⟨mem,out⟩ := Finset.mem_filter.mp hs
    have pay : GradeWeight.price (d+1)≤(Pool S).card := by
      rw [GradeWeight.price,ite_eq_left (by omega)]
      exact UniformCardPool20258.pool_floor (by omega : N≤2^18) (legal.1 S mem) out
        (by omega) (by omega) (long mem) le_rfl
    omega
  have bound : H.card≤GradeWeight.single N m t :=
    (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans count
  have sum := Finset.sum_le_sum each
  rw [Finset.sum_const,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,smul_eq_mul,
    mul_comm H.card,mul_comm H.card] at sum
  have expense := sum.trans (Nat.add_le_add
    (Finset.sum_le_sum_of_subset_of_nonneg (show H⊆G from Finset.filter_subset _ _)
      (fun _ _ _ => Nat.zero_le _)) (Nat.mul_le_mul_left _ bound))
  have width := steps_in_ground (by omega : 62≤N)
  have aps := actual_AP_partition (k:=d) (by omega) legal steps width
    (fun _ _ S hs => long (subset G _ hs))
  rw [←compact_tail_eq (a:=40) (by omega) width] at aps
  have split : (G.filter IsAP).card+H.card+D.card=F.card := by
    rw [show (G.filter IsAP).card+H.card=G.card from Finset.card_filter_add_card_filter_not _,
      Nat.add_comm]
    exact Finset.card_filter_add_card_filter_not _
  have cap := CenterFill.total (k:=d) (p:=0) (h:=h) (by omega) legal (by omega) (fun hs _ => long hs)
  unfold fits grid at ok
  unfold B at bad
  rw [Nat.choose_two_right] at bad
  apply settle split short _ cap expense (ok.trans (Nat.mul_le_mul_left _ (by omega))) (by omega) (by omega)
  omega

private def box (n m t d h r : ℕ) : Bool :=
  decide (fits n n (t-1) h 0 (r*n) ∧
    fits n n d h 0 ((h-GradeWeight.price (d+1))*GradeWeight.single n m t+
      h*(n+d.choose 2*(d+1-t))))

private def ranks (m t d h r : ℕ) :=
  (List.range' 3 (m-2)).all fun a => (List.range' 3 (min a d-2)).all fun b =>
    decide (GradePair.charge 696 h (t-1) a b≤r*696)

/-- A second application of the shadow estimate. The first one forces
a common pair on the short prefix. The second one omits this prefix. -/
private theorem raise_min {N m t d h r M l u : ℕ}
    {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    (lo : 400≤N) (hi : N≤696) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F m c T)
    (pair : GradePair.Possible N m F) (least : ∀ S∈F, t≤S.card)
    (low : l≤N) (high : N≤u) (sm : m≤M) (up : M≤37)
    (len : 3≤t) (top : t≤d) (small : d<549) (rate : (N+1)/2≤h)
    (test : ranks M t d h r=true)
    (tab : (List.range' l (u+1-l)).all (fun n => box n M t d h r)=true) :
    ∀ S∈F, t+1≤S.card := by
  have cfg := List.all_eq_true.mp tab N (List.mem_range'_1.mpr ⟨low,by omega⟩)
  obtain ⟨short,long⟩ := of_decide_eq_true cfg
  intro S hs
  by_contra! smaller
  have hit : ∃ S∈F, S.card≤t := ⟨S,hs,by omega⟩
  have key := GradePair.shared (d:=d) pair (by omega) least hit rate short (by
    apply List.all_eq_true.mpr
    intro a ha
    obtain ⟨al,ah⟩ := List.mem_range'_1.mp ha
    have row := List.all_eq_true.mp test a (List.mem_range'_1.mpr ⟨al,by omega⟩)
    apply List.all_eq_true.mpr
    intro b hb
    obtain ⟨bl,bh⟩ := List.mem_range'_1.mp hb
    have paid := of_decide_eq_true (List.all_eq_true.mp row b hb)
    apply decide_eq_true
    have x := GradePair.scale (a:=a) lo hi (by omega)
    have y := GradePair.scale (a:=b) lo hi (by omega)
    have id {i : ℕ} (small : i≤37) :
        i*(N-2)-i*(i-1)/2=SparseSmall39.DegreeBudget N i := by
      have k := SparseSmall39.degreeBudget_closed N i (by omega) (by omega)
      rw [Nat.choose_two_right] at k
      omega
    unfold GradePair.charge at paid ⊢
    dsimp only at paid ⊢
    rw [id (i:=a) (by omega),id (i:=b) (by omega)]
    apply le_of_mul_le_mul_right _ (by decide : 0<696)
    linarith only [Nat.mul_le_mul_left (h-GradeWeight.price b) x,
      Nat.mul_le_mul_left ((h-GradeWeight.price a)*(t-1)) y,Nat.mul_le_mul_right N paid])
  apply not_le_of_gt bad (bound lo (by omega) law cut len top small least hit key rate ?_)
  unfold fits GradeWeight.single at long ⊢
  exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right sm 1)) _))) _)) _) long

def level (N : ℕ) := if N<578 then 0 else if N<606 then 16 else if N<635 then 17
  else if N<654 then 18 else if N<686 then 19 else 20

theorem five {N m : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    (lo : 400≤N) (hi : N≤696) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F m c T) (left : 1≤m) (small : m≤level N) :
    ∀ S∈F, 5≤S.card := by
  have pair := GradePair.necessary lo (by omega) law bad cut
  unfold level at small
  have high : 555≤N := by split_ifs at small <;> omega
  have least : ∀ S∈F, 4≤S.card := by
    have l := GradePair.lower lo (by omega : N≤698) (by
      unfold GradeLayers.ceiling GradeWindow.lastSize GradeWindow.cutoff
      split_ifs at small ⊢ <;> omega : m<GradeLayers.ceiling N) pair
    simpa only [ite_eq_left high] using l
  split_ifs at small
  · omega
  · exact raise_min (l:=578) (u:=605) (M:=16) (d:=13) (h:=460) (r:=21875) lo hi law bad cut pair least
      (by omega) (by omega) small (by decide) (by decide) (by decide) (by decide) (by omega)
      (by decide +kernel) (by decide +kernel)
  · exact raise_min (l:=606) (u:=634) (M:=17) (d:=14) (h:=490) (r:=24667) lo hi law bad cut pair least
      (by omega) (by omega) small (by decide) (by decide) (by decide) (by decide) (by omega)
      (by decide +kernel) (by decide +kernel)
  · exact raise_min (l:=635) (u:=653) (M:=18) (d:=15) (h:=525) (r:=27959) lo hi law bad cut pair least
      (by omega) (by omega) small (by decide) (by decide) (by decide) (by decide) (by omega)
      (by decide +kernel) (by decide +kernel)
  · exact raise_min (l:=654) (u:=685) (M:=19) (d:=16) (h:=510) (r:=28218) lo hi law bad cut pair least
      (by omega) (by omega) small (by decide) (by decide) (by decide) (by decide) (by omega)
      (by decide +kernel) (by decide +kernel)
  · exact raise_min (l:=686) (u:=696) (M:=20) (d:=17) (h:=540) (r:=31190) lo hi law bad cut pair least
      (by omega) (by omega) small (by decide) (by decide) (by decide) (by decide) (by omega)
      (by decide +kernel) (by decide +kernel)

end JSP233.GradeShared
