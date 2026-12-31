module

public import Erdos272.Graded.N400.GradeStripCore

@[expose] public section
namespace JSP233.GradeSmall
open StarCompletion StarResources30 LongTerminal35 APGeometry NonIntervalAP47
open FamilyReflect43 GradeGap
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ}

/-- Length at which three avoiders have overlap at least four. -/
def cutoff (n : ℕ) := (2*n+4)/3

/-- Write w for the number of positions left over after fitting the
interval to the right of the root. Each surviving exceptional strip
has a linear upper bound in w. -/
private theorem total (w a b c d e f g : ℕ)
    (ha : 60*a≤8*w+2) (hb : 150*b≤18*w+82) (hc : 200*c≤4*w+46)
    (hd : 350*d≤14*w+186) (he : 630*e≤10*w+370)
    (hf : 990*f≤6*w+634) (hg : 1430*g≤2*w+978) :
    2*(a+b+c+d+e+f+g+min 3 (w+1))≤w+4 := by
  by_cases large : 28≤w
  · omega
  have tiny : (List.range 28).all (fun x => decide (2*((8*x+2)/60+(18*x+82)/150+
      (4*x+46)/200+(14*x+186)/350+(10*x+370)/630+(6*x+634)/990+
      (2*x+978)/1430+min 3 (x+1))≤x+4))=true := by decide +kernel
  have ok := of_decide_eq_true (List.all_eq_true.mp tiny w (List.mem_range.mpr (by omega)))
  have part (m x y : ℕ) (p : 0<m) (h : m*x≤y) : x≤y/m :=
    (Nat.le_div_iff_mul_le p).mpr (by rw [mul_comm]; exact h)
  apply le_trans _ ok
  apply Nat.mul_le_mul_left
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (part 60 a _ (by decide) ha) (part 150 b _ (by decide) hb))
      (part 200 c _ (by decide) hc)) (part 350 d _ (by decide) hd)) (part 630 e _ (by decide) he))
      (part 990 f _ (by decide) hf)) (part 1430 g _ (by decide) hg)) le_rfl

private theorem strips {t w : ℕ} (mild : 7*w+38≤5*t ∨ (12≤t ∧ w≤5)) :
    2*((t+w)/4-t/3 + ((t+w)/6-t/5) + ((t+w)/8-t/5) + ((t+w)/10-t/7) +
      ((t+w)/14-t/9) + ((t+w)/18-t/11) + ((t+w)/22-t/13) + min 3 (w+1)) ≤ w+4 := by
  refine total w ((t+w)/4-t/3) ((t+w)/6-t/5) ((t+w)/8-t/5) ((t+w)/10-t/7)
    ((t+w)/14-t/9) ((t+w)/18-t/11) ((t+w)/22-t/13)
    ?_ ?_ (by omega) (by omega) (by omega) (by omega) (by omega)
  · rcases mild with h|h
    · omega
    have z : (t+w)/4-t/3=0 := by omega
    omega
  rcases mild with h|h
  · omega
  by_cases a : w≤3
  · have z : (t+w)/6-t/5=0 := by omega
    omega
  have z : (t+w)/6-t/5≤1 := by omega
  omega

private theorem cost {n c t : ℕ} (lo : 16≤n) (pos : 1≤c)
    (size : 2*n+2≤3*t ∨ 7*n+31≤12*t) (room : c+t≤n) :
    (holes n c t).card + (c-1)/2 + min 3 (n-t+1-c) ≤ (n-t+3)/2 := by
  have vanish (m j : ℕ) (hj : 0<j) (h : 12*j≤7*m) : (n-c)/m-t/j=0 := by
    apply Nat.sub_eq_zero_of_le
    apply (Nat.le_div_iff_mul_le hj).mpr
    have a := Nat.div_mul_le_self (n-c) m
    have b := Nat.mul_le_mul_left ((n-c)/m) h
    rw [mul_left_comm _ 12, mul_left_comm _ 7] at b
    omega
  let w := n-c-t
  have mild : 7*w+38≤5*t ∨ (12≤t ∧ w≤5) := by unfold w; omega
  have width : t+w=n-c := by unfold w; omega
  have h := strips mild
  rw [width] at h
  have bound : (holes n c t).card ≤
      ∑ p∈exceptions, ((n-c)/p.1-t/(p.1-p.2)) := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum ?_)
    intro p hp
    exact Finset.card_image_le.trans_eq (Nat.card_Ioc _ _)
  simp [exceptions] at bound
  rw [vanish 12 7 (by decide) (by decide),vanish 16 9 (by decide) (by decide),
    vanish 26 15 (by decide) (by decide),vanish 30 17 (by decide) (by decide)] at bound
  have le : (holes n c t).card≤ (n-c)/4-t/3+((n-c)/6-t/5)+((n-c)/8-t/5)+
      ((n-c)/10-t/7)+((n-c)/14-t/9)+((n-c)/18-t/11)+((n-c)/22-t/13) := by
    simpa only [add_zero,zero_add,add_assoc] using bound
  have v := (Nat.mul_le_mul_left 2 (Nat.add_le_add_right le (min 3 (w+1)))).trans h
  clear bound h le
  unfold w at v
  omega

/-- A crooked member meeting a long interval in more than half its
length contains the same two consecutive central points. -/
private theorem middle {S T : Finset ℤ} {a b : ℕ}
    (ap : IsAP (S∩T)) (iv : T=Interval (a,b))
    (half : T.card+2≤2*(S∩T).card) {u : ℤ}
    (left : (b:ℤ)+1≤u+(S∩T).card) (right : u+2≤(a:ℤ)+(S∩T).card) :
    u∈S ∧ u+1∈S := by
  obtain ⟨d,p,h,mem⟩ := (isAP_iff_exists_APAt _).mp ap
  have nz : (S∩T).Nonempty := ⟨p,mem⟩
  have first := Finset.min'_mem _ nz
  have last := Finset.max'_mem _ nz
  have bounds (x) (hx : x∈S∩T) : (a:ℤ)≤x ∧ x≤b := by
    have := (Finset.mem_inter.mp hx).2
    rw [iv] at this
    exact Finset.mem_Icc.mp this
  have l := (bounds _ first).1
  have r := (bounds _ last).2
  have len : T.card=((b:ℤ)+1-a).toNat := by simp only [iv, Interval, Int.card_Icc]
  have span := apAt_span_eq h nz
  have one : d=1 := by
    by_contra ne
    have := h.1
    have := mul_le_mul_of_nonneg_right (by omega : (2:ℤ)≤d)
      (by omega : 0≤((S∩T).card:ℤ)-1)
    omega
  subst d
  simp only [one_mul] at span
  constructor <;> exact (Finset.mem_inter.mp (apAt_fill h first last (by omega) (by omega) (one_dvd _))).1

private def Dense (N : ℕ) (F : Finset (Finset ℤ)) (c : ℤ) (k : ℕ) : Prop :=
  (2*N+2≤3*k ∧ ∀ S∈Avoiders F c, k≤S.card) ∨
  (7*N+31≤12*k ∧ ∀ S∈Avoiders F c, ∀ T∈Avoiders F c, k≤(S∩T).card)

private def margin (N k : ℕ) := (N-1)/4-(N-k+3)/2

private theorem right {c k : ℕ} (lo : 16≤N) (hi : N≤698)
    (hc : (c:ℤ)∈Ground N) (side : 2*c≤N+1) (law : Legal (Ground N) F)
    (cond : Dense N F c k)
    (has : ∃ S∈Avoiders F (c:ℤ), IsAP S) : F.card+margin N k≤B N := by
  let E := (Avoiders F (c:ℤ)).filter fun S => ¬IsAP S
  let G := F \ E
  have sub : E⊆F := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have bad (S) (hs : S∈E) : ¬IsAP S := (Finset.mem_filter.mp hs).2
  have gc : G⊆F := Finset.sdiff_subset
  have lawG : Legal (Ground N) G := ⟨fun S hs => law.1 S (gc hs),
    fun S hs T ht => law.2 S (gc hs) T (gc ht)⟩
  have ne : (Avoiders G (c:ℤ)).Nonempty := by
    obtain ⟨S,s,ap⟩ := has
    obtain ⟨mem,miss⟩ := Finset.mem_filter.mp s
    exact ⟨S,Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨mem,fun h => bad S h ap⟩,miss⟩⟩
  have pos : 1≤c := by have := (mem_ground N _).mp hc; omega
  have ap (S) (hs : S∈Avoiders G (c:ℤ)) : IsAP S := by
    obtain ⟨mem,miss⟩ := Finset.mem_filter.mp hs
    by_contra h
    exact (Finset.mem_sdiff.mp mem).2 (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨gc mem,miss⟩,h⟩)
  obtain ⟨T,ht,least⟩ := Finset.exists_min_image (Avoiders G (c:ℤ)) Finset.card ne
  obtain ⟨inG,out⟩ := Finset.mem_filter.mp ht
  have t : T∈Avoiders F (c:ℤ) := Finset.mem_filter.mpr ⟨gc inG,out⟩
  have mode : 2*N+2≤3*k ∨ 7*N+31≤12*k := cond.imp And.left And.left
  obtain ⟨w,size,half,span,wide⟩ : ∃ w : ℕ, k≤T.card ∧
      T.card+2≤2*w ∧ N+1≤T.card+w ∧ ∀ S∈Avoiders F (c:ℤ), w≤(S∩T).card := by
    rcases cond with ⟨h,large⟩|⟨h,common⟩
    · have lower := large T t
      refine ⟨T.card+k+1-N,lower,by omega,by omega,?_⟩
      intro S s
      have := overlap hc law s t
      have := large S s
      omega
    have low := common T t T t
    rw [Finset.inter_self] at low
    have top := Finset.card_le_card (law.1 T (gc inG))
    rw [ground_card] at top
    exact ⟨k,low,by omega,by omega,fun S s => common S s T t⟩
  have width : 56*N≤100*T.card := by omega
  let L := N+1-T.card
  let R := c+T.card
  have iv : ∀ S∈Avoiders G (c:ℤ), ∃ a b : ℕ,
      c<a ∧ a≤L ∧ R≤b ∧ b≤N ∧ S=Interval (a,b) :=
    fun S hs => GradeDense.interval lo side pos (lawG.1 S (Finset.mem_filter.mp hs).1)
      (Finset.mem_filter.mp hs).2 (ap S hs) (by omega) (least S hs)
  obtain ⟨a,b,ca,al,rb,bn,ivT⟩ := iv T ht
  have lr : L≤R := by unfold L R; omega
  have lenT : T.card=((b:ℤ)+1-a).toNat := by simp only [ivT,Interval,Int.card_Icc]
  let u := max (L:ℤ) (b+1-(w:ℤ))
  have key (S) (hs : S∈E) :
      u∈S∩Finset.Icc (L:ℤ) R ∧ u+1∈S∩Finset.Icc (L:ℤ) R := by
    have s := (Finset.mem_filter.mp hs).1
    have neST : S≠T := by intro eq; exact bad S hs (eq.symm ▸ ap T ht)
    have := wide S s
    have h := middle (u:=u) (law.2 S (sub hs) T (gc inG) neST) ivT
      (by omega) (by unfold u; omega) (by unfold u L; omega)
    unfold u L R
    exact ⟨Finset.mem_inter.mpr ⟨h.1,Finset.mem_Icc.mpr (by omega)⟩,
      Finset.mem_inter.mpr ⟨h.2,Finset.mem_Icc.mpr (by omega)⟩⟩
  obtain ⟨I,hv,hIA,hG⟩ := actual_avoider_interval_encoding N c L R G iv
  have nz : I.Nonempty := by
    rw [←hIA] at ht
    obtain ⟨p,hp,_⟩ := Finset.mem_image.mp ht
    exact ⟨p,hp⟩
  let H := RootPart G (c:ℤ)
  have root : Rooted H c := fun S hs => (Finset.mem_filter.mp hs).2
  have inc : H∪Intervals I⊆F := by unfold H; rwa [←hG]
  have leg : Legal (Ground N) (H∪Intervals I) := by unfold H; rwa [←hG]
  have incI : Intervals I⊆F := Finset.subset_union_right.trans inc
  have ext := PrimitiveReturn.outside law sub bad key I hv nz incI
  have edge := PrimitiveReturn.boundary N c L R H I pos lr hv nz leg root
  have endpt := actual_small_boundary_payment N c L R H I pos lr hv nz leg root
  have hull : T⊆PrimitiveReturn.hull I := by
    rw [←hIA] at ht
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
    exact Finset.subset_biUnion_of_mem _ hp
  have len := Finset.card_le_card hull
  have room : c+T.card≤N := rb.trans bn
  have bill := cost lo pos (by omega) room
  have long (p) (hp : p∈I) : T.card≤(Interval p).card :=
    least (Interval p) (by rw [←hIA]; exact Finset.mem_image_of_mem _ hp)
  have sum : G.card+E.card=F.card := Finset.card_sdiff_add_card_eq_card sub
  rw [←sum,hG,add_assoc]
  apply GradeTerminal.finish lo hi pos (by omega) lr hv leg root (by omega) long
  unfold margin
  omega

private theorem payment {d : ℕ} (lo : 16≤N) (hi : N≤698) (hc : c∈Ground N)
    (law : Legal (Ground N) F) (cond : Dense N F c d)
    (has : ∃ T∈Avoiders F c, IsAP T) : F.card+margin N d≤B N := by
  have left {G : Finset (Finset ℤ)} {x : ℤ} (pos : x∈Ground N) (side : 2*x≤(N:ℤ)+1)
      (leg : Legal (Ground N) G) (h : Dense N G x d)
      (ap : ∃ S∈Avoiders G x, IsAP S) : G.card+margin N d≤B N := by
    have := (mem_ground _ _).mp pos
    have eq : (x.toNat:ℤ)=x := by omega
    exact right (c:=x.toNat) lo hi (by rwa [eq]) (by omega) leg (by rwa [eq]) (by rwa [eq])
  by_cases side : 2*c≤(N:ℤ)+1
  · exact left hc side law cond has
  rw [←family_card N F]
  have mirror (S) (s : S∈Avoiders (Family N F) (Point N c)) : Set N S∈Avoiders F c := by
    obtain ⟨mem,miss⟩ := Finset.mem_filter.mp s
    exact Finset.mem_filter.mpr ⟨(mem_family _ _ _).mp mem,by rwa [mem_set]⟩
  apply left ((point_ground N c).mpr hc) (by unfold Point; omega) ((family_legal_iff N F).mpr law)
  · rcases cond with ⟨hd,big⟩|⟨hd,big⟩
    · exact .inl ⟨hd,fun S s => by simpa only [set_card] using big _ (mirror S s)⟩
    exact .inr ⟨hd,fun S s T t => by
      simpa only [←set_inter,set_card] using big _ (mirror S s) _ (mirror T t)⟩
  obtain ⟨T,t,ap⟩ := has
  obtain ⟨f,m⟩ := Finset.mem_filter.mp t
  exact ⟨Set N T,Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ f,by
    rwa [mem_set,point_involutive]⟩,(set_isAP_iff N T).mpr ap⟩

/-- The short-avoider count grows with the threshold and with the
excess of the putative counterexample over the target bound. -/
theorem profile {k : ℕ} (lo : 16≤N) (hi : N≤698) (hc : c∈Ground N)
    (law : Legal (Ground N) F) (counter : B N<F.card)
    (size : 2*N+2≤3*k) (fit : k≤N) :
    F.card+(N-1)/4≤B N+((Avoiders F c).filter fun S => S.card<k).card+(N-k+3)/2 := by
  let A := Avoiders F c
  let U := A.filter fun S => S.card<k
  let D := A \ U
  have sub : U⊆A := Finset.filter_subset _ _
  have long : D⊆A := Finset.sdiff_subset
  have big (S) (s : S∈D) : k≤S.card := by
    obtain ⟨mem,out⟩ := Finset.mem_sdiff.mp s
    exact le_of_not_gt (fun h => out (Finset.mem_filter.mpr ⟨mem,h⟩))
  change F.card+(N-1)/4≤B N+U.card+(N-k+3)/2
  by_contra! small
  by_cases has : ∃ T∈D, IsAP T
  · have uf : U⊆F := sub.trans (Finset.filter_subset _ _)
    have leg : Legal (Ground N) (F \ U) :=
      ⟨fun S hs => law.1 S (Finset.mem_sdiff.mp hs).1,
        fun S hs T ht => law.2 S (Finset.mem_sdiff.mp hs).1 T (Finset.mem_sdiff.mp ht).1⟩
    have eq : Avoiders (F \ U) c=D := by ext; simp [D,A,Avoiders,and_assoc,and_comm]
    have ok := payment (d:=k) lo hi hc leg (.inl ⟨size,by rwa [eq]⟩) (by rwa [eq])
    have := Finset.card_sdiff_add_card_eq_card uf
    unfold margin at ok; omega
  have cap := exterior hc law long size fit big (fun S s h => has ⟨S,s,h⟩)
  have part : D.card+U.card=A.card := Finset.card_sdiff_add_card_eq_card sub
  have joint : F.card+N≤B N+A.card+(CommonKernel (Ground N) F c).card :=
    JointResources31.actual_completion_payment N F c hc law
  let r := (CommonKernel (Ground N) F c).card
  have dense : 7*N+31≤12*r := by unfold r; omega
  by_cases some : ∃ T∈A, IsAP T
  · have common (S) (s : S∈A) (T) (t : T∈A) : r≤(S∩T).card := by
      apply Finset.card_le_card
      intro x hx
      have := (Finset.mem_filter.mp hx).2
      exact Finset.mem_inter.mpr ⟨this S s,this T t⟩
    have := payment (d:=r) lo hi hc law (.inr ⟨dense,common⟩) some
    omega
  have bad (S) (s : S∈A) : ¬IsAP S := fun h => some ⟨S,s,h⟩
  by_cases two : 2≤A.card
  · have h := AnchorCompletion38.actual_crooked_large_kernel_payment N F c hc law two
      (by unfold r at dense; omega) bad
    omega
  exact not_le_of_gt counter (StarBoundConcrete30.best_omitter_threshold_unconditional
    N F c hc law bad (by unfold A at two; omega))

/-- Every point must have at least floor((N-1)/12) short avoiders. -/
theorem many (lo : 16≤N) (hi : N≤698) (hc : c∈Ground N)
    (law : Legal (Ground N) F) (counter : B N<F.card) :
    (N-1)/12≤((Avoiders F c).filter fun S => 3*S.card<2*N+2).card := by
  have h := profile (k:=cutoff N) lo hi hc law counter (by unfold cutoff; omega)
    (by unfold cutoff; omega)
  rw [show ((Avoiders F c).filter fun S => 3*S.card<2*N+2)=
      ((Avoiders F c).filter fun S => S.card<cutoff N) by
    apply Finset.filter_congr
    intro S _
    clear h
    unfold cutoff
    omega]
  have rem : (N-1)/12+(N-cutoff N+3)/2≤(N-1)/4+1 := by
    clear h
    unfold cutoff
    have check : (List.range 12).all
        (fun x => decide ((x+4-(2*x+6)/3)/2≤x/4+1))=true := by decide +kernel
    let x := (N-1)%12
    have eq : N=12*((N-1)/12)+x+1 := by unfold x; omega
    have u : x<12 := by unfold x; omega
    have := of_decide_eq_true (List.all_eq_true.mp check x (List.mem_range.mpr u))
    have t : (2*N+4)/3 = 8*((N-1)/12)+(2*x+6)/3 := by omega
    have v : (N-1)/4 = 3*((N-1)/12)+x/4 := by omega
    have y : (N-(2*N+4)/3+3)/2 = 2*((N-1)/12)+(x+4-(2*x+6)/3)/2 := by omega
    omega
  omega

/-- Without any AP avoider the kernel has size at most one. The
long-member capacity now pays for all but at least k avoiders. -/
theorem crooked {k : ℕ} (hc : c∈Ground N) (law : Legal (Ground N) F)
    (counter : B N<F.card) (bad : ∀ S∈Avoiders F c, ¬IsAP S)
    (size : 2*N+2≤3*k) (fit : k≤N) :
    k≤((Avoiders F c).filter fun S => S.card<k).card := by
  let A := Avoiders F c
  have two : 2≤A.card := by
    by_contra! tiny
    exact not_le_of_gt counter (StarBoundConcrete30.best_omitter_threshold_unconditional
      N F c hc law bad (by unfold A at tiny; omega))
  have small : (CommonKernel (Ground N) F c).card<2 := by
    by_contra! large
    have := AnchorCompletion38.actual_crooked_large_kernel_payment N F c hc law two large bad
    omega
  have count : N≤A.card := by
    have := JointResources31.actual_counterexample_joint_deficit N F c hc law counter
    unfold A; omega
  let D := A.filter fun S => ¬S.card<k
  have sub : D⊆A := Finset.filter_subset _ _
  have cap := exterior hc law sub size fit
    (fun S s => le_of_not_gt (Finset.mem_filter.mp s).2) (fun S s => bad S (sub s))
  have part : (A.filter fun S => S.card<k).card+D.card=A.card :=
    Finset.card_filter_add_card_filter_not _
  change k≤(A.filter fun S => S.card<k).card
  omega

end
end JSP233.GradeSmall
