module

public import Erdos272.Graded.N400.GradeOmitted
public import Erdos272.Graded.N400.GradeDense
public import Erdos272.Graded.N400.GradeRectangle
public import Erdos272.Retention.N712.GapCoreTail
public import Erdos272.Arithmetic.N1310.Dual1310Harmonic
public import Erdos272.Counting.ShortAP208

@[expose] public section
namespace JSP233.GradeEscape
open StarCompletion StarResources30 CrossLine30 JointResources31 HarmonicAbel29
open LowSteps32 StarMidpoint67702 PrivatePairExistence IntrinsicTriples208
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 32000

variable {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ}

/-- A short transversal forces progressions of length at least four
through the root. Count the triples separately so the loss is only N-1. -/
private theorem lower (lo : 16≤N) (hc : c∈Ground N) (law : Legal (Ground N) F)
    {T : Finset ℤ} (ht : T∈Avoiders F c) (sz : T.card+1≤N) :
    (F.card : ℝ) ≤ (Avoiders F c).card+(CommonKernel (Ground N) F c).card+
      ((N-1:ℕ):ℝ)+ShortTransversal20258.rootPrice N T.card+(APLarge (RootPart F c)).card := by
  let G := RootPart F c
  let C := RootPart (CrookedMembers F) c
  have cover : G⊆APSmall G ∪ APTriples G ∪ C ∪ APLarge G := by
    intro S hs
    have mem := Finset.mem_filter.mp hs
    by_cases ap : IsAP S
    · by_cases big : 4≤S.card
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs,ap,big⟩)
      apply Finset.mem_union_left
      apply Finset.mem_union_left
      by_cases three : S.card=3
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs,ap,three⟩)
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs,ap,by omega⟩)
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨mem.1,ap⟩,mem.2⟩))
  have size := (Finset.card_le_card cover).trans (Finset.card_union_le ..)
  have p := Finset.card_union_le (APSmall G ∪ APTriples G) C
  have q := Finset.card_union_le (APSmall G) (APTriples G)
  have two := root_small_card_le_kernel c (Ground N) F law
  have three : (APTriples G).card≤N-1 := ShortAP208.actual_rooted_three_AP_count hc
    (fun S hs => law.1 S (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1)
    (fun S hs => (Finset.mem_filter.mp hs).2.1) (fun S hs => (Finset.mem_filter.mp hs).2.2)
    (fun S hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2)
  have sum := root_avoider_card_partition F c
  obtain ⟨mem,miss⟩ := Finset.mem_filter.mp ht
  have root := MixedOmitter20258.actual_quadratic (by omega : 2≤N) law mem miss sz
  calc
    _ ≤ (Avoiders F c).card+(CommonKernel (Ground N) F c).card+
        ((N-1:ℕ):ℝ)+C.card+(APLarge G).card := by
      exact_mod_cast (show F.card≤(Avoiders F c).card+(CommonKernel (Ground N) F c).card+
        (N-1)+C.card+(APLarge G).card by unfold G at *; omega)
    _ ≤ _ := add_le_add_left (add_le_add_right root _) _

/-- Rooted progressions and crooked members use the same pairs.
Keep the quadratic saving from the missing part of the transversal. -/
def bill (n t y h : ℝ) : Prop :=
  100*n-33600+16*((n-1)*(n-2)/2-t*n+(t^2+3*t)/2+1+(n-1)/4-
    (n-1)^2/66-(n-1)*(2*h+1/3)) ≤ 116*y

theorem pressure (lo : 16≤N) (hi : N≤698) (hc : c∈Ground N)
    (law : Legal (Ground N) F) (counter : B N<F.card)
    {T : Finset ℤ} (ht : T∈Avoiders F c) (sm : T.card+1≤N)
    {h : ℝ} (harm : Harmonic ((N-1)/3)≤h) :
    bill N T.card ((Avoiders F c).card+((CommonKernel (Ground N) F c).card:ℝ)) h := by
  let A := APLarge (RootPart F c)
  have tail := GapCoreTail.small_total N c A
    (fun S hs => law.1 S (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1)
    (fun _ hs => (Finset.mem_filter.mp hs).2.1)
    (fun _ hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2)
    (fun _ hs => (Finset.mem_filter.mp hs).2.2) hc
  have budget := GradeRectangle.budget hi hc law
  have mass := lower lo hc law ht sm
  have nh := mul_le_mul_of_nonneg_left harm (Nat.cast_nonneg (α:=ℝ) (N-1))
  have near : 4*(N.choose 2:ℝ)+N+4≤4*F.card := by
    exact_mod_cast (show 4*N.choose 2+N+4≤4*F.card by unfold B at counter; omega)
  rw [Nat.cast_choose_two] at near budget
  have nn : ((N-1:ℕ):ℝ)=(N:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1≤N),Nat.cast_one]
  rw [nn] at tail budget mass nh
  unfold ShortTransversal20258.rootPrice at mass
  unfold bill
  linarith only [mass,near,tail,nh,budget]

/-- The coefficient of (n-t)² is kept until after multiplying the estimate
by n. The loss of one unit accounts for the common kernel. -/
private theorem scale {n t y : ℝ} (hn : 400≤n) (ht : 22*n≤100*t) (small : 1000*t≤590*n)
    (data : (426≤n ∧ bill n t y (6050/1000)) ∨ bill n t y (5600/1000)) :
    27.4*(n-t)^2-2.32*n^2 ≤ n*(y-1) := by
  have pos : 0≤n := by linarith only [hn]
  have core : (385/1000)^2*n^2≤(n-t)^2 := by
    have a : 385/1000*n≤n-t := by linarith only [small,pos]
    simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) a 2
  have large : 0≤8*(n-t)^2-16/66*n^2 := by linarith only [core,sq_nonneg n]
  rcases data with ⟨hi,b⟩|b
  · unfold bill at b
    linarith only [mul_le_mul_of_nonneg_left b pos,mul_nonneg (sub_nonneg.mpr hi) large,
      mul_le_mul_of_nonneg_right hi pos,mul_le_mul_of_nonneg_right ht pos,core,sq_nonneg n]
  unfold bill at b
  linarith only [mul_le_mul_of_nonneg_left b pos,mul_nonneg (sub_nonneg.mpr hn) large,
    mul_le_mul_of_nonneg_right hn pos,sq_nonneg (t-4/9*n),sq_nonneg n]

/-- Subtract the chord of the quartic between 0.22 and 0.59.
The remainder factors into the two distances and a positive quadratic. -/
private theorem product {n t : ℝ} (hn : 400≤n) (left : 22*n≤100*t) (right : 1000*t≤590*n) :
    n^4/6 < (27.4*(n-t)^2-3.96*n^2+2*n*t)*(263/1000*t^2) := by
  have np : 0<n := by linarith
  have tp : 0≤t := by linarith
  have a : 0≤t-0.22*n := by linarith
  have b : 0≤0.59*n-t := by linarith
  have q : 0≤ -27.4*t^2+30.606*n*t+(0.81*30.606+27.4*0.22*0.59-23.44)*n^2 := by
    linarith only [mul_nonneg tp (show 0≤30.606*n-27.4*t by linarith),sq_nonneg n]
  linarith only [mul_nonneg (mul_nonneg a b) q,mul_nonneg b (pow_nonneg np.le 3),pow_pos np 4]

private theorem volume {E : Finset (Finset ℤ)} {t : ℕ} (lo : 400≤N) (hi : N≤698)
    (law : Legal (Ground N) E) (bad : ∀ S∈E, ¬IsAP S) (least : ∀ S∈E, t≤S.card)
    (small : 1000*t≤590*N) (left : 22*N≤100*t) (minT : 94≤t) :
    (N:ℝ)*E.card < 27.4*((N:ℝ)-t)^2-3.96*(N:ℝ)^2+2*N*t := by
  by_contra! many
  have each (S) (hs : S∈E) : 263/1000*(t:ℝ)^2≤(Pool S).card := by
    have len := least S hs
    have s := JointAvoiders.pool_margin (by omega : N≤2^11) (law.1 S hs) (bad S hs) (by omega)
    have large : (94:ℝ)≤S.card := by exact_mod_cast (show 94≤S.card by omega)
    have tr : (t:ℝ)≤S.card := by exact_mod_cast len
    linarith only [s,pow_le_pow_left₀ (Nat.cast_nonneg t) tr 2,
      mul_nonneg (sub_nonneg.mpr large) (Nat.cast_nonneg (α:=ℝ) S.card),large]
  have cap := actual_capacity law
  rw [ground_card] at cap
  have total : (∑ S∈E,((Pool S).card:ℝ))≤N.choose 3 := by exact_mod_cast cap
  have sum := (Finset.sum_le_sum each).trans total
  rw [Finset.sum_const,nsmul_eq_mul,APResidual208.cast_choose_three] at sum
  have h : (400:ℝ)≤N := by exact_mod_cast lo
  have full := product (t:=(t:ℝ)) h (by exact_mod_cast left) (by exact_mod_cast small)
  have paid := mul_le_mul_of_nonneg_right many (show 0≤263/1000*(t:ℝ)^2 by positivity)
  have n := Nat.cast_nonneg (α:=ℝ) N
  linarith only [mul_le_mul_of_nonneg_left sum n,full,paid,
    mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (N:ℝ)),sq_nonneg (N:ℝ)]

/-- When the avoiding family has a two-point core, use the whole kernel
of the crooked subfamily as an anchor. -/
private theorem kernel {E : Finset (Finset ℤ)}
    (law : Legal (Ground N) E) (bad : ∀ S∈E, ¬IsAP S)
    (inc : E⊆Avoiders F c) {T : Finset ℤ} (ht : T∈Avoiders F c) (small : T.card<N) :
    let k := (CommonKernel (Ground N) F c).card
    E.card+k≤N ∨ k≤1 := by
  have sub : CommonKernel (Ground N) F c⊆PrivateFinset.Kernel (Ground N) E := fun x hx =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,fun S hs => (Finset.mem_filter.mp hx).2 S (inc hs)⟩
  have size := Finset.card_le_card sub
  dsimp only
  by_cases two : 2≤E.card
  · by_cases many : 2≤(PrivateFinset.Kernel (Ground N) E).card
    · have cap := AnchorGeometry38.actual_kernel_capacity _ _ two many law bad
      rw [ground_card] at cap
      omega
    omega
  have h := Finset.card_le_card (show CommonKernel (Ground N) F c⊆T from fun x hx =>
    (Finset.mem_filter.mp hx).2 T ht)
  omega

noncomputable def escapes (F : Finset (Finset ℤ)) (c : ℤ) := (Avoiders F c).filter IsAP

/-- The two low-end shadow estimates suffice up to size 93.
Adding twice the transversal size preserves monotonicity of the bill. -/
private theorem firstSizes {n t y : ℝ} (lo : 400≤n) (b : bill n t y (5600/1000))
    (a : y+2*t≤16.64*n+1) (e : 60≤t → y+2*t≤13.64*n+1) (whole : t≤59 ∨ 60≤t)
    (sm : t≤93) : False := by
  unfold bill at b
  have line {x : ℝ} (xt : t≤x) (cap : x≤93) :
      100*n-33600+16*((n-1)*(n-2)/2-x*n+(x^2+32*x)/2+1+(n-1)/4-
        (n-1)^2/66-(n-1)*(2*(5600/1000)+1/3)) ≤ 116*(y+2*t) := by
    linarith only [b,mul_nonneg (sub_nonneg.mpr xt) (show 0≤2*n-x-t-32 by linarith)]
  rcases whole with little|big
  · linarith only [line little (by norm_num),a,sq_nonneg (n-400),lo]
  linarith only [line sm le_rfl,e big,sq_nonneg (n-400),lo]

/-- Even with both kinds of avoiders present, the linear charge for
progressions plus twice the minimum size exceeds 1.64 times the ground. -/
theorem many (lo : 400≤N) (hi : N≤698) (hc : c∈Ground N)
    (law : Legal (Ground N) F) (counter : B N<F.card)
    (root : ∀ S∈F, S.card≤GradeWindow.cutoff N → c∈S)
    (few : ((CrookedMembers F).filter (fun S => c∉S)).card<GradeOmitted.factor N*N) :
    13*N<25*(escapes F c).card ∧
      ∀ T∈Avoiders F c, 41*N<25*((escapes F c).card+2*T.card) := by
  let E := (CrookedMembers F).filter fun S => c∉S
  let J := (escapes F c).card
  let K := (CommonKernel (Ground N) F c).card
  change E.card<GradeOmitted.factor N*N at few
  change 13*N<25*J ∧ ∀ T∈Avoiders F c, 41*N<25*(J+2*T.card)
  have inc : E⊆Avoiders F c := fun S hs => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1,(Finset.mem_filter.mp hs).2⟩
  have sub := inc.trans (Finset.filter_subset _ _)
  have legal : Legal (Ground N) E := ⟨fun S hs => law.1 S (sub hs),
    fun S hs U hu => law.2 S (sub hs) U (sub hu)⟩
  have bad (S) (hs : S∈E) : ¬IsAP S := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
  have part : J+E.card=(Avoiders F c).card := by
    have eq : E=(Avoiders F c).filter fun S => ¬IsAP S := by
      ext S
      simp only [E,Avoiders,CrookedMembers,Finset.mem_filter]
      tauto
    rw [eq]
    exact Finset.card_filter_add_card_filter_not _
  obtain ⟨S,hs,out,short⟩ := GradeDense.short lo hi hc law counter
  have mm : S∈Avoiders F c := Finset.mem_filter.mpr ⟨hs,out⟩
  obtain ⟨T,ht,least⟩ := Finset.exists_min_image (Avoiders F c) Finset.card ⟨S,mm⟩
  have sz := least S mm
  have ker : E.card+K≤N ∨ K≤1 := kernel legal bad inc ht (by omega)
  have minE (U) (hu : U∈E) := least U (inc hu)
  suffices main : 13*N<25*J ∧ 41*N<25*(J+2*T.card) from
    ⟨main.1,fun U hu => by have := least U hu; omega⟩
  have small : 1000*T.card<590*N := by omega
  suffices more : 41*N<25*(J+2*T.card) from ⟨by omega,more⟩
  by_contra! lack
  let y : ℝ := (Avoiders F c).card+(K:ℝ)
  have h : (400:ℝ)≤N := by exact_mod_cast lo
  have sm : 1000*(T.card:ℝ)≤590*N := by exact_mod_cast small.le
  have state : (22*N≤100*T.card ∧ 94≤T.card) ∧
      (((426:ℝ)≤N ∧ bill N T.card y (6050/1000)) ∨ bill N T.card y (5600/1000)) := by
    by_cases high : 426≤N
    · have b : bill N T.card y (6050/1000) := pressure (by omega) hi hc law counter ht (by omega)
        (Dual1310Harmonic.bound 236 6050 (show (N-1)/3≤236 by omega) (by decide +kernel))
      have nh : (426:ℝ)≤N := by exact_mod_cast high
      refine ⟨?_,.inl ⟨nh,b⟩⟩
      have size : E.card<11*N := few.trans_le (Nat.mul_le_mul_right N (by
        unfold GradeOmitted.factor; split_ifs <;> omega))
      have above : 25*y≤316*N+25 := by
        unfold y
        exact_mod_cast (show 25*((Avoiders F c).card+K)≤316*N+25 by omega)
      have left : 22*N≤100*T.card := by
        by_contra! below
        have r : 100*(T.card:ℝ)<22*N := by exact_mod_cast below
        have core := pow_le_pow_left₀ (show (0:ℝ)≤0.78*N by positivity)
          (show 0.78*(N:ℝ)≤N-T.card by linarith only [r]) 2
        unfold bill at b
        linarith only [b,above,core,nh,mul_le_mul_of_nonneg_right nh (Nat.cast_nonneg (α:=ℝ) N),
          Nat.cast_nonneg (α:=ℝ) T.card]
      omega
    have b : bill N T.card y (5600/1000) := pressure (by omega) hi hc law counter ht (by omega)
      (Dual1310Harmonic.bound 142 5600 (show (N-1)/3≤142 by omega) (by decide +kernel))
    refine ⟨?_,.inr b⟩
    by_contra no
    have size : E.card<15*N := few.trans_le (Nat.mul_le_mul_right N (by
      unfold GradeOmitted.factor; split_ifs <;> omega))
    have a : 25*y+50*T.card≤416*N+25 := by
      unfold y
      exact_mod_cast (show 25*((Avoiders F c).card+K)+50*T.card≤416*N+25 by omega)
    apply firstSizes h b (by linarith only [a]) _ (by exact_mod_cast (show T.card≤59 ∨ 60≤T.card by omega))
      (by exact_mod_cast (show T.card≤93 by omega))
    intro wide
    have good : 60≤T.card := by exact_mod_cast wide
    have e : E.card<12*N := GradeOmitted.low lo (by omega) hc law counter.le root
      (fun U hu => good.trans (least U hu))
    have a : 25*y+50*T.card≤341*N+25 := by
      unfold y
      exact_mod_cast (show 25*((Avoiders F c).card+K)+50*T.card≤341*N+25 by omega)
    linarith only [a]
  have l := state.1.1
  have q := scale (n:=(N:ℝ)) (t:=(T.card:ℝ)) h (by exact_mod_cast l) sm state.2
  have v := volume lo hi legal bad minE small.le l state.1.2
  have np := Nat.cast_nonneg (α:=ℝ) N
  have alt : 25*y+50*T.card≤66*N ∨ 25*y+50*T.card≤25*E.card+41*N+25 := by
    unfold y
    exact_mod_cast (show 25*((Avoiders F c).card+K)+50*T.card≤66*N ∨
      25*((Avoiders F c).card+K)+50*T.card≤25*E.card+41*N+25 by omega)
  rcases alt with a|a
  · linarith only [q,mul_le_mul_of_nonneg_left a np,sq_nonneg ((T.card:ℝ)-0.59*N),
      mul_le_mul_of_nonneg_left sm np,sq_nonneg (N:ℝ),h]
  linarith only [q,v,mul_le_mul_of_nonneg_left a np]

theorem few_upper (lo : 400≤N) (hi : N≤698) (hc : c∈Ground N) (law : Legal (Ground N) F)
    (root : ∀ S∈F, S.card≤GradeWindow.cutoff N → c∈S)
    (few : 25*(escapes F c).card≤13*N) : F.card≤B N := by
  by_contra! bad
  exact not_le_of_gt (many lo hi hc law bad root (GradeOmitted.bound lo hi hc law bad.le root)).1 few

theorem progression (lo : 400≤N) (hi : N≤698) (hc : c∈Ground N)
    (law : Legal (Ground N) F) (counter : B N<F.card)
    (root : ∀ S∈F, S.card≤GradeWindow.cutoff N → c∈S)
    (few : ((CrookedMembers F).filter (fun S => c∉S)).card<GradeOmitted.factor N*N) :
    ∃ P∈F, c∉P ∧ IsAP P := by
  have := (many lo hi hc law counter root few).1
  obtain ⟨P,hP⟩ := Finset.card_pos.mp (show 0<(escapes F c).card by omega)
  obtain ⟨mem,ap⟩ := Finset.mem_filter.mp hP
  exact ⟨P,(Finset.mem_filter.mp mem).1,(Finset.mem_filter.mp mem).2,ap⟩

theorem upper (lo : 400≤N) (hi : N≤698) (hc : c∈Ground N)
    (law : Legal (Ground N) F) (root : ∀ S∈F, S.card≤GradeWindow.cutoff N → c∈S)
    (crooked : ∀ S∈F, c∉S → ¬IsAP S) : F.card≤B N := by
  by_contra! bad
  obtain ⟨S,hs,miss,ap⟩ := progression lo hi hc law bad root (GradeOmitted.bound lo hi hc law bad.le root)
  exact crooked S hs miss ap

end JSP233.GradeEscape
