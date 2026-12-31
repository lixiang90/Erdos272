module

public import Erdos272.Graded.N400.GradeKernel
import all Erdos272.Graded.N400.GradeKernel
public import Erdos272.Graded.N400.GradeTerminal
public import Erdos272.Geometry.FamilyReflect43
public import Erdos272.Counting.NonIntervalAP47
public import Erdos272.Retention.N724.FlankRestore

@[expose] public section
namespace JSP233.GradeDense
open StarCompletion StarResources30 LongTerminal35 APGeometry NonIntervalAP47
open FamilyReflect43 SourceBridge208 NearAP36 IntrinsicTriples208 CoreUnionSource200000
open StarArithmetic130000 CorrelatedSource118533
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {N : ℕ} {A : Finset (Finset ℤ)}

private theorem capacity {x v : ℝ} (lo : 16≤N) (hi : N<699) (law : Legal (Ground N) A)
    (pos : 0<x) (ok : 996/1000≤6*v*x) (each : ∀ S∈A,x*(N:ℝ)^2≤(Pool S).card) :
    (A.card:ℝ)≤v*N := by
  have cap := actual_capacity law
  rw [ground_card] at cap
  have total : (∑ S∈A,((Pool S).card:ℝ))≤N.choose 3 := by exact_mod_cast cap
  have sum := (Finset.sum_le_sum each).trans total
  rw [Finset.sum_const,nsmul_eq_mul,APResidual208.cast_choose_three] at sum
  have high : (16:ℝ)≤N := by exact_mod_cast lo
  have np : (0:ℝ)<N := by linarith only [high]
  have top : (N:ℝ)≤698 := by exact_mod_cast (show N≤698 by omega)
  apply le_of_mul_le_mul_right _ (show 0<x*(N:ℝ)^2 by positivity)
  linarith only [sum,mul_le_mul_of_nonneg_right ok (pow_nonneg np.le 3),
    mul_le_mul_of_nonneg_right high np.le,mul_le_mul_of_nonneg_right top (sq_nonneg (N:ℝ)),np]

/-- A third very short core would force the union of three members
past the ground, since each pairwise intersection is itself an AP. -/
theorem three (law : Legal (Ground N) A)
    (small : ∀ S∈A,N+3*MaxAPSize S<3*S.card) : A.card≤2 := by
  by_contra! many
  obtain ⟨S,hs⟩ := Finset.card_pos.mp (show 0<A.card by omega)
  have k := Finset.card_erase_add_one hs
  obtain ⟨T,h⟩ := Finset.card_pos.mp (show 0<(A.erase S).card by omega)
  obtain ⟨ts,ht⟩ := Finset.mem_erase.mp h
  obtain ⟨U,u,ut⟩ := Finset.exists_mem_ne (by omega : 1<(A.erase S).card) T
  obtain ⟨us,hu⟩ := Finset.mem_erase.mp u
  have cost (X) (i : X∈A) (Y) (j : Y∈A) (ne : X≠Y) : N+3*(X∩Y).card<3*X.card := by
    have := AP_card_le_max (law.2 X i Y j ne) Finset.inter_subset_left
    have := small X i
    omega
  have p := Finset.card_union_add_card_inter S T
  have q := Finset.card_union_add_card_inter (S∪T) U
  rw [show (S∪T)∩U=S∩U∪T∩U by ext; simp; tauto] at q
  have room := Finset.card_le_card (Finset.union_subset
    (Finset.union_subset (law.1 S hs) (law.1 T ht)) (law.1 U hu))
  rw [ground_card] at room
  have := Finset.card_union_le (S∩U) (T∩U)
  have := cost S hs T ht ts.symm
  have u := cost U hu S hs us
  rw [Finset.inter_comm] at u
  have := cost T ht U hu ut.symm
  omega

/-- A progression longer than half the ground by more than one
contains the middle pair. Its step must already be one. -/
private theorem middle {S : Finset ℤ} (lo : 16≤N) (sub : S⊆Ground N) (long : N+2≤2*MaxAPSize S) :
    (N:ℤ)/2∈S ∧ (N:ℤ)/2+1∈S := by
  have := maxAPSize_le_card S
  obtain ⟨a,d,pos,inc,_⟩ := MaximumCore208.actual_maximum_core (by omega) sub
  have bounds (i : ℕ) (hi : i<MaxAPSize S) :
      1≤(a:ℤ)+i*(d:ℤ) ∧ (a:ℤ)+i*(d:ℤ)≤N :=
    (mem_ground N _).mp (sub (inc ((mem_grid ..).mpr ⟨i,hi,rfl⟩)))
  have h0 := (bounds 0 (by omega)).1
  have h1 := (bounds (MaxAPSize S-1) (by omega)).2
  simp only [Nat.cast_zero,zero_mul] at h0
  have hd : d=1 := by
    by_contra ne
    have prod := mul_le_mul_of_nonneg_left (by omega : (2:ℤ)≤d) (Int.natCast_nonneg (MaxAPSize S-1))
    omega
  subst d
  simp only [Nat.cast_one,mul_one] at h1
  constructor <;> apply inc <;> apply (mem_grid ..).mpr
  · exact ⟨((N:ℤ)/2-a).toNat,by omega,by simp only [Nat.cast_one,mul_one]; omega⟩
  · exact ⟨((N:ℤ)/2+1-a).toNat,by omega,by simp only [Nat.cast_one,mul_one]; omega⟩

/-- A short core consumes private triples. Test the two endpoints of the
cubic after removing the at most two cores too short for that estimate. -/
theorem flexible {q t l x v p : ℝ} (lo : 16≤N) (hi : N<699) (np : q≤N) (qp : 0<q)
    (law : Legal (Ground N) A) (large : ∀ S∈A,t*N≤S.card)
    (ll : 179/1000≤l) (tl : l+334/1000≤t) (th : t≤80/100)
    (size : 12≤l*q) (pp : 0≤p) (price : p*(l*q)+3/2≤2715/10000*(l*q))
    (pos : 0<x) (ok : 996/1000≤6*v*x)
    (left : x≤q*p*l^2*(t-l))
    (right : x≤q*p*(201/400)^2*(t-201/400)) :
    ((A.filter fun S => ¬(201*N+399)/400≤MaxAPSize S).card:ℝ)≤v*N+2 := by
  have minCore := size.trans (mul_le_mul_of_nonneg_left np (show 0≤l by linarith only [ll]))
  let k := (201*N+399)/400
  let D := A.filter fun S => ¬k≤MaxAPSize S
  let M := D.filter fun S => l*N≤(MaxAPSize S:ℝ)
  let V := D.filter fun S => ¬l*N≤(MaxAPSize S:ℝ)
  have nn := Nat.cast_nonneg (α:=ℝ) N
  have part : M.card+V.card=D.card := Finset.card_filter_add_card_filter_not _
  have few : V.card≤2 := by
    have inc : V⊆A := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    exact three (A:=V) (N:=N) ⟨fun S h => law.1 S (inc h),
      fun S h T t => law.2 S (inc h) T (inc t)⟩ (fun S h => by
      have small := lt_of_not_ge (Finset.mem_filter.mp h).2
      exact_mod_cast (show (N:ℝ)+3*MaxAPSize S<3*S.card by
        linarith only [small,large S (inc h),mul_le_mul_of_nonneg_right tl nn,nn]))
  have d : (M.card:ℝ)≤v*N := by
    have inc : M⊆A := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    apply capacity (x:=x) lo hi
      ⟨fun S hs => law.1 S (inc hs),fun S hs U hu => law.2 S (inc hs) U (inc hu)⟩
      pos ok
    intro S hm
    obtain ⟨hd,wide⟩ := Finset.mem_filter.mp hm
    obtain ⟨hs,short⟩ := Finset.mem_filter.mp hd
    have s := large S hs
    have kg : 400*k≤201*N+399 := by unfold k; omega
    have big : 12≤MaxAPSize S := by exact_mod_cast minCore.trans wide
    let a : ℝ := MaxAPSize S
    have := maxAPSize_le_card S
    have pay := actual_eight_star_source (by omega : N≤2^18) (law.1 S hs) (by omega) (by omega)
    have mass : (Defect S:ℝ)*UnitBound (MaxAPSize S)≤(Pool S).card := by
      exact_mod_cast (show Defect S*UnitBound (MaxAPSize S)≤(Pool S).card from
        (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans pay)
    have cost : p*a^2≤UnitBound (MaxAPSize S) := by
      have al := (mul_le_mul_of_nonneg_left np (show 0≤l by linarith only [ll])).trans wide
      have slope : p≤2715/10000 := by
        by_contra! no
        linarith only [price,mul_pos (sub_pos.mpr no) (show 0<l*q by linarith only [size])]
      have point : p*a+3/2≤2715/10000*a := by
        linarith only [price,mul_nonneg (sub_nonneg.mpr slope) (sub_nonneg.mpr al)]
      unfold a at *
      linarith only [DescentAvoiders.unit (MaxAPSize S),
        mul_le_mul_of_nonneg_right point (Nat.cast_nonneg (α:=ℝ) (MaxAPSize S))]
    have sz : t*N≤a+Defect S := by
      rw [show a+Defect S=(S.card:ℝ) by
        unfold a
        exact_mod_cast (show MaxAPSize S+Defect S=S.card by
          unfold Defect; have := maxAPSize_le_card S; omega)]
      exact s
    have ml : a≤201/400*N := by
      unfold a
      linarith only [show 400*(MaxAPSize S:ℝ)≤201*N by
        exact_mod_cast (show 400*MaxAPSize S≤201*N by omega)]
    apply le_trans _ mass
    apply GradeWindow.cubic (a:=a) (p:=p) (t:=t) (l:=l) (b:=201/400)
      np qp (by linarith only [ll,tl]) pp (by linarith only [ll])
      (by linarith only [th,tl]) (by linarith only [ll,th]) wide sz
      (by linarith only [ml,sz]) cost left right (Nat.cast_nonneg _)
  change (D.card:ℝ)≤v*N+2
  linarith only [d,show (V.card:ℝ)≤2 by exact_mod_cast few,
    show (M.card:ℝ)+V.card=D.card by exact_mod_cast part]

theorem few {q t l x v : ℝ} (lo : 400≤N) (hi : N<699) (np : q≤N) (qp : 0<q)
    (law : Legal (Ground N) A) (large : ∀ S∈A,t*N≤S.card)
    (ll : 179/1000≤l) (tl : l+334/1000≤t) (th : t≤80/100)
    (pos : 0<x) (ok : 996/1000≤6*v*x)
    (left : x≤q*(25/100)*l^2*(t-l))
    (right : x≤q*(25/100)*(201/400)^2*(t-201/400)) :
    ((A.filter fun S => ¬(201*N+399)/400≤MaxAPSize S).card:ℝ)≤v*N+2 := by
  apply flexible (q:=N) (p:=25/100) (l:=l) (x:=x) (by omega) hi le_rfl
    (qp.trans_le np) law large ll tl th _ (by norm_num) _ pos ok
  · exact left.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right np (by norm_num)) (sq_nonneg _))
      (by linarith only [tl]))
  · exact right.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right np (by norm_num)) (sq_nonneg _))
      (by linarith only [ll,tl]))
  all_goals
    linarith only [mul_le_mul_of_nonneg_right ll (Nat.cast_nonneg (α:=ℝ) N),
      show (400:ℝ)≤N by exact_mod_cast lo]

/-- All but one member through adjacent points have distinct private
points outside that entire member. -/
theorem exterior {Ω : Finset ℤ} {J : Finset (Finset ℤ)} {u : ℤ}
    (law : Legal Ω J) (bad : ∀ S∈J, ¬IsAP S)
    (key : ∀ S∈J, u∈S ∧ u+1∈S) {T : Finset ℤ} (mem : T∈J) :
    J.card+T.card≤Ω.card+1 := by
  let D := J.erase T
  let e := D.equivFin.symm
  let A : Fin D.card → ℤ → Prop := fun i x => x∈(e i).val
  have data (i) : (e i).val≠T ∧ (e i).val∈J := Finset.mem_erase.mp (e i).property
  have ap (i) (S) (hs : S∈J) (ne : (e i).val≠S) :
      PrivateUnion.IsAP (fun x => A i x ∧ x∈S) := by
    have h := (PrivateFinset.isAP_iff_predicate _).mp (law.2 _ (data i).2 S hs ne)
    simpa only [Finset.mem_inter] using h
  have cap := PrivateUnion.family_le_exterior_capacity_of_adjacent 1 u A (fun x => x∈T)
    (Ω \ T).toList (by decide)
    (fun i h => bad _ (data i).2 ((PrivateFinset.isAP_iff_predicate _).mpr h)) (key _ mem).1
    (fun i => (key _ (data i).2).1) (fun i => (key _ (data i).2).2)
    (by intros; omega) (fun i => PrivateUnion.IsAP_same_step_of_adjacent 1 u (A i) _
      (by decide) (ap i T mem (data i).1) ⟨(key _ (data i).2).1,(key _ mem).1⟩
      ⟨(key _ (data i).2).2,(key _ mem).2⟩ (fun _ h => h.1) (by intros;omega))
    (fun i j ne => ap i _ (data j).2 (fun h => ne (e.injective (Subtype.ext h))))
    (fun i x hx miss => Finset.mem_toList.mpr
      (Finset.mem_sdiff.mpr ⟨law.1 _ (data i).2 hx,miss⟩))
  unfold D at cap
  rw [Finset.length_toList,Finset.card_erase_of_mem mem] at cap
  have h := Finset.card_sdiff_add_card_eq_card (law.1 _ mem)
  omega

theorem interval {n t c : ℕ} {S : Finset ℤ}
    (lo : 16≤n) (small : 2*c≤n+1) (hc : 1≤c) (inside : S⊆Ground n)
    (miss : (c:ℤ)∉S) (ap : IsAP S) (size : 56*n≤100*t) (lower : t≤S.card) :
    ∃ a b : ℕ, c<a ∧ a≤n+1-t ∧ c+t≤b ∧ b≤n ∧ S=Interval (a,b) := by
  obtain ⟨d,p,hd,hp⟩ := (isAP_iff_exists_APAt S).mp ap
  rw [StarBoundConcrete30.ground_eq_Icc] at inside
  have span := apAt_card_span hd ⟨p,hp⟩ inside
  have eq : d=1 := by
    by_contra ne
    have pos := hd.1
    have := mul_le_mul_of_nonneg_right (by omega : (2:ℤ)≤d) (by omega : (0:ℤ)≤S.card-1)
    omega
  subst d
  obtain ⟨l,r,he⟩ := actual_step_one_interval hd
  rw [he] at inside miss lower
  rw [Int.card_Icc] at lower
  have a := (Finset.mem_Icc.mp (inside (Finset.mem_Icc.mpr (by omega : l≤l ∧ l≤r)))).1
  have b := (Finset.mem_Icc.mp (inside (Finset.mem_Icc.mpr (by omega : l≤r ∧ r≤r)))).2
  rw [Finset.mem_Icc] at miss
  exact ⟨l.toNat,r.toNat,by omega,by omega,by omega,by omega,
    by simpa only [Interval,Int.toNat_of_nonneg (by omega : 0≤l),Int.toNat_of_nonneg (by omega : 0≤r)] using he⟩

private theorem right {N c : ℕ} {F : Finset (Finset ℤ)}
    (lo : 270≤N) (hi : N≤698) (hc : (c:ℤ)∈Ground N) (side : 2*c≤N+1)
    (law : Legal (Ground N) F) (large : ∀ S∈F, (c:ℤ)∉S → GradeTerminal.rate N*N≤200*S.card) :
    F.card≤B N := by
  let E := (Avoiders F (c:ℤ)).filter fun S => ¬IsAP S
  let G := F \ E
  have sub : E⊆F := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have bad (S) (hs : S∈E) : ¬IsAP S := (Finset.mem_filter.mp hs).2
  have lawE : Legal (Ground N) E := ⟨fun S hs => law.1 S (sub hs),
    fun S hs T ht => law.2 S (sub hs) T (sub ht)⟩
  let k := (201*N+399)/400
  have lower (S) (hs : S∈E) := large S (sub hs) (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
  let J := E.filter fun S => k≤MaxAPSize S
  have incl : J⊆E := Finset.filter_subset _ _
  have part : J.card+(E.filter fun S => ¬k≤MaxAPSize S).card = E.card :=
    Finset.card_filter_add_card_filter_not (s:=E) _
  have base : 112*N≤GradeTerminal.rate N*N := by unfold GradeTerminal.rate; split <;> omega
  have cap : (2000*(E.filter fun S => ¬k≤MaxAPSize S).card≤229*N+4000 ∧ 400≤N) ∨
      (1000*(E.filter fun S => ¬k≤MaxAPSize S).card≤128*N+2000 ∧ GradeTerminal.rate N=116) := by
    by_cases high : 400≤N
    · have rate : GradeTerminal.rate N=112 := ite_eq_left high
      refine .inl ⟨?_,high⟩
      have a := few (q:=400) (l:=202/1000) (t:=56/100) (x:=145/100) (v:=229/2000)
        high (by omega) (by exact_mod_cast high) (by norm_num) lawE (fun S hs => by
          linarith only [show 56*(N:ℝ)≤100*S.card by
            exact_mod_cast (show 56*N≤100*S.card by have := lower S hs; omega)])
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact_mod_cast (show (2000:ℝ)*(E.filter fun S => ¬k≤MaxAPSize S).card≤229*N+4000 by
        unfold k;linarith only [a])
    have rate : GradeTerminal.rate N=116 := ite_eq_right high
    refine .inr ⟨?_,rate⟩
    have a := flexible (q:=270) (l:=24/100) (t:=58/100) (p:=248/1000) (x:=13/10)
      (v:=128/1000) (by omega) (by omega) (by exact_mod_cast lo) (by norm_num) lawE
      (fun S hs => by
        have := lower S hs
        rw [rate] at this
        linarith only [show 116*(N:ℝ)≤200*S.card by exact_mod_cast this])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact_mod_cast (show (1000:ℝ)*(E.filter fun S => ¬k≤MaxAPSize S).card≤128*N+2000 by
      unfold k;linarith only [a])
  have core (S) (hs : S∈J) :
      (N:ℤ)/2∈S ∧ (N:ℤ)/2+1∈S := by
    have := (Finset.mem_filter.mp hs).2
    exact middle (by omega) (lawE.1 S (incl hs)) (by unfold k at this;omega)
  have gc : G⊆F := Finset.sdiff_subset
  have lawG : Legal (Ground N) G := ⟨fun S hs => law.1 S (gc hs),
    fun S hs T ht => law.2 S (gc hs) T (gc ht)⟩
  by_cases ne : (Avoiders G (c:ℤ)).Nonempty
  swap
  · have all (S) (hs : S∈Avoiders F (c:ℤ)) : ¬IsAP S := by
      obtain ⟨mem,miss⟩ := Finset.mem_filter.mp hs
      intro ap
      exact ne ⟨S,Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨mem,
        fun h => (bad S h) ap⟩,miss⟩⟩
    have eq : Avoiders F (c:ℤ) = E := (Finset.filter_true_of_mem all).symm
    have small : E.card<N := by
      by_cases h : J.Nonempty
      · obtain ⟨S,hs⟩ := h
        have bound := exterior (J:=J) (Ω:=Ground N) (u:=(N:ℤ)/2)
          ⟨fun S hs => lawE.1 S (incl hs),fun S hs T ht => lawE.2 S (incl hs) T (incl ht)⟩
          (fun S hs => bad S (incl hs)) core hs
        rw [ground_card] at bound
        have := lower S (incl hs)
        omega
      rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty] at part
      omega
    by_cases two : 2≤(Avoiders F (c:ℤ)).card
    · by_cases kernel : 2≤(CommonKernel (Ground N) F (c:ℤ)).card
      · have := AnchorCompletion38.actual_crooked_large_kernel_payment N F c hc law two kernel all
        omega
      exact JointResources31.actual_kernel_capacity_bound N F c hc law (by rw [eq]; omega)
    exact StarBoundConcrete30.best_omitter_threshold_unconditional N F c hc law all (by omega)
  have pos : 1≤c := by have := (mem_ground N _).mp hc; omega
  have ap (S) (hs : S∈Avoiders G (c:ℤ)) : IsAP S := by
    obtain ⟨mem,miss⟩ := Finset.mem_filter.mp hs
    by_contra h
    exact (Finset.mem_sdiff.mp mem).2 (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨gc mem,miss⟩,h⟩)
  obtain ⟨T,ht,least⟩ := Finset.exists_min_image (Avoiders G (c:ℤ)) Finset.card ne
  obtain ⟨inG,out⟩ := Finset.mem_filter.mp ht
  have scaled := large T (gc inG) out
  have width : 56*N≤100*T.card := by omega
  let L := N+1-T.card
  let R := c+T.card
  have iv : ∀ S∈Avoiders G (c:ℤ), ∃ a b : ℕ,
      c<a ∧ a≤L ∧ R≤b ∧ b≤N ∧ S=Interval (a,b) :=
    fun S hs => interval (by omega) side pos (lawG.1 S (Finset.mem_filter.mp hs).1)
      (Finset.mem_filter.mp hs).2 (ap S hs) width (least S hs)
  obtain ⟨a,b,ca,al,rb,bn,_⟩ := iv T ht
  have lr : L≤R := by unfold L R; omega
  have key (S) (hs : S∈J) :
      (N:ℤ)/2∈S∩Finset.Icc (L:ℤ) R ∧ (N:ℤ)/2+1∈S∩Finset.Icc (L:ℤ) R := by
    unfold L R
    exact ⟨Finset.mem_inter.mpr ⟨(core S hs).1,Finset.mem_Icc.mpr (by omega)⟩,
      Finset.mem_inter.mpr ⟨(core S hs).2,Finset.mem_Icc.mpr (by omega)⟩⟩
  obtain ⟨I,hv,hIA,hG⟩ := actual_avoider_interval_encoding N c L R G iv
  have nz : I.Nonempty := by
    rw [←hIA] at ht
    obtain ⟨p,hp,_⟩ := Finset.mem_image.mp ht
    exact ⟨p,hp⟩
  let H := RootPart G (c:ℤ)
  have root : Rooted H c := fun S hs => (Finset.mem_filter.mp hs).2
  have inc : H∪Intervals I⊆F := by unfold H; rwa [←hG]
  have leg : Legal (Ground N) (H∪Intervals I) := by unfold H; rwa [←hG]
  have few : 2*(E.card-J.card)≤R-L+2*GradeTerminal.extra N c := by
    unfold R L GradeTerminal.extra
    rcases cap with _|⟨_,rate⟩
    · omega
    rw [rate] at scaled
    omega
  have charge := GradeInterior.price pos (by omega) lr (by omega) hv nz law inc root sub
    (fun S hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2) bad incl _ few key
  have long (p) (hp : p∈I) : GradeTerminal.rate N*N≤200*(Interval p).card := by
    have h := least (Interval p) (by rw [←hIA]; exact Finset.mem_image_of_mem _ hp)
    omega
  have sum : G.card+E.card=F.card := Finset.card_sdiff_add_card_eq_card sub
  rw [←sum,hG]
  exact GradeTerminal.bound lo hi pos (by omega) lr hv leg root long _ charge

/-- The long-interval argument works for every position of the root. -/
theorem scaled {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ}
    (lo : 270≤N) (hi : N≤698) (hc : c∈Ground N) (law : Legal (Ground N) F)
    (large : ∀ S∈F, c∉S → GradeTerminal.rate N*N≤200*S.card) : F.card≤B N := by
  have left {H : Finset (Finset ℤ)} {x : ℤ} (hx : x∈Ground N) (side : 2*x≤(N:ℤ)+1)
      (leg : Legal (Ground N) H) (big : ∀ S∈H, x∉S → GradeTerminal.rate N*N≤200*S.card) : H.card≤B N := by
    have pos := (mem_ground N x).mp hx
    have eq : (x.toNat:ℤ)=x := by omega
    exact right (c:=x.toNat) lo hi (by rwa [eq]) (by omega) leg (by rwa [eq])
  by_cases side : 2*c≤(N:ℤ)+1
  · exact left hc side law large
  rw [←family_card N F]
  apply left ((point_ground N c).mpr hc) (by unfold Point; omega) ((family_legal_iff N F).mpr law)
  intro S hs miss
  have h := large _ ((mem_family N F S).mp hs) (by rw [mem_set]; exact miss)
  rw [set_card] at h
  exact h

theorem upper {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ}
    (lo : 400≤N) (hi : N≤698) (hc : c∈Ground N) (law : Legal (Ground N) F)
    (large : ∀ S∈F, c∉S → 56*N≤100*S.card) : F.card≤B N := by
  apply scaled (by omega) hi hc law
  intro S hs out
  rw [show GradeTerminal.rate N=112 from ite_eq_left lo]
  have := large S hs out
  omega

theorem short58 {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ}
    (lo : 270≤N) (hi : N≤399) (hc : c∈Ground N) (law : Legal (Ground N) F)
    (counter : B N<F.card) : ∃ S∈Avoiders F c, 100*S.card<58*N := by
  by_contra! no
  apply counter.not_ge (scaled (by omega) (by omega) hc law ?_)
  intro S hs out
  rw [show GradeTerminal.rate N=116 from ite_eq_right (by omega)]
  have := no S (Finset.mem_filter.mpr ⟨hs,out⟩)
  omega

/-- Each ground point has an avoiding member of size strictly below 56 percent. -/
theorem short {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ}
    (lo : 400≤N) (hi : N≤698) (hc : c∈Ground N) (law : Legal (Ground N) F)
    (counter : B N<F.card) : ∃ S∈F, c∉S ∧ 100*S.card<56*N := by
  by_contra! no
  exact not_le_of_gt counter (upper lo hi hc law no)

end
end JSP233.GradeDense
