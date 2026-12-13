module

public import Erdos272.Counting.EndpointAP208
public import Erdos272.Global.PreparedClasses50
public import Erdos272.Resources.ActualPreparation208
public import Erdos272.Arithmetic.N1600.SpikeSigma

@[expose] public section
namespace JSP233.FusionBoundary
open StarCompletion APGeometry APCount41 APPrepare49 PreparedWitness48 PreparedClasses50
open LongTerminal35 WitnessInterval43 PrivatePairExistence DenseDeletion40 EndpointAP208
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- Code each boundary witness by the other point in its private pair. -/
private theorem witnesses {N : ℕ} {F C : Finset (Finset ℤ)} {c L : ℤ}
    (hF : Legal (Ground N) F) (hCF : C⊆F) (hc : ∀ S∈C,c∈S)
    (hL : ∀ S∈C,BoundaryWitness S c L) :
    ∃ Y : Finset ℤ, Y⊆Ground N ∧ Y.card=C.card ∧
      ∀ y∈Y, ∀ S∈F, IsAP S → c∈S → L∈S → y∉S := by
  let X := {S // S∈C}
  have hex : ∀ S:X,∃ x:ℤ,IntrinsicPair c S.val {L,x} := by
    intro S
    obtain ⟨Q,hw,hLQ⟩ := hL S.val S.property
    obtain ⟨a,b,_hab,hrep⟩ := Finset.card_eq_two.mp hw.1
    rw [hrep] at hLQ
    simp only [Finset.mem_insert,Finset.mem_singleton] at hLQ
    rcases hLQ with hLa|hLb
    · exact ⟨b,by simpa only [hrep,←hLa] using hw⟩
    · exact ⟨a,by simpa only [hrep,←hLb,Finset.pair_comm] using hw⟩
  choose x hx using hex
  have hm : ∀ S:X,x S∈Ground N := fun S=>hF.1 S.val (hCF S.property) ((hx S).2.2.1 (by simp))
  have hi : Function.Injective x := by
    intro S T he
    apply Subtype.ext
    apply actual_intrinsic_member_eq hF (hCF S.property) (hCF T.property)
      (hc S.val S.property) (hc T.val T.property) (hx S)
    rw [he]
    exact (hx T).2.2.1
  refine ⟨Finset.univ.image x, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨S,_,rfl⟩ := Finset.mem_image.mp hy
    exact hm S
  · rw [Finset.card_image_of_injective _ hi,Finset.card_univ]
    exact Fintype.card_coe _
  · intro y hy T ht ap root last hyt
    obtain ⟨S,_,rfl⟩ := Finset.mem_image.mp hy
    have eq := actual_intrinsic_member_eq hF (hCF S.property) ht (hc S.val S.property)
      root (hx S) (Finset.insert_subset_iff.mpr ⟨last,Finset.singleton_subset_iff.mpr hyt⟩)
    exact (hx S).2.2.2 ⟨T,ap,Finset.insert_subset_iff.mpr
      ⟨root,Finset.insert_subset_iff.mpr ⟨last,Finset.singleton_subset_iff.mpr hyt⟩⟩,eq.ge⟩

/-- A unit progression starting at c reaches the set to the right of L.
The two unit classes use disjoint codes on opposite sides of c. -/
private theorem shared {N : ℕ} {F C : Finset (Finset ℤ)} {c L : ℤ} {P : Finset ℤ}
    (law : Legal (Ground N) F) (lt : c<L) (sub : C⊆F) (root : ∀ S∈C,c∈S)
    (wit : ∀ S∈C,BoundaryWitness S c L) (mem : P∈F) (lower : ∀ x∈P,L≤x)
    (hit : ∀ S∈HighCut F c L, c∈S) :
    C.card+((LowCut F c).filter fun S => Step S=1).card+
      ((HighCut F c L).filter fun S => Step S=1).card ≤ N := by
  let U := (LowCut F c).filter fun S => Step S=1
  let V := (HighCut F c L).filter fun S => Step S=1
  obtain ⟨Y,ys,yc,free⟩ := witnesses law sub root wit
  have left (S) (hs : S∈U) : S∈F ∧ IsAP S ∧ c∈S ∧ L∈S ∧ L≤High S ∧ S=Finset.Icc c (High S) := by
    obtain ⟨h,step⟩ := Finset.mem_filter.mp hs
    obtain ⟨m,ap,_⟩ := actual_large_AP_member (Finset.mem_filter.mp h).1
    have low : Low S=c := (Finset.mem_filter.mp h).2
    have first := (low_spec (isAP_nonempty ap)).1
    rw [low] at first
    have neq : S≠P := fun e => lt.not_ge (lower c (e ▸ first))
    obtain ⟨x,hx⟩ := isAP_nonempty (law.2 S m P mem neq)
    obtain ⟨xp,xq⟩ := Finset.mem_inter.mp hx
    have reach := (lower x xq).trans ((high_spec (isAP_nonempty ap)).2 x xp)
    have interval := actual_step_one_Icc ap step
    rw [low] at interval
    exact ⟨m,ap,first,interval.symm ▸ Finset.mem_Icc.mpr ⟨lt.le,reach⟩,reach,interval⟩
  have right (S) (hs : S∈V) : S∈F ∧ IsAP S ∧ c∈S ∧ L∈S ∧ Low S<c ∧ S=Finset.Icc (Low S) L := by
    obtain ⟨h,step⟩ := Finset.mem_filter.mp hs
    obtain ⟨h',last⟩ := Finset.mem_filter.mp h
    obtain ⟨big,ne⟩ := Finset.mem_filter.mp h'
    obtain ⟨m,ap,_⟩ := actual_large_AP_member big
    have top := (high_spec (isAP_nonempty ap)).1
    have interval := actual_step_one_Icc ap step
    rw [last] at top interval
    exact ⟨m,ap,hit S h,top,lt_of_le_of_ne ((low_spec (isAP_nonempty ap)).2 c (hit S h)) ne,interval⟩
  have injU : Set.InjOn High (↑U : Set (Finset ℤ)) := by
    intro S hs T ht eq
    have a := (left S hs).2.2.2.2.2
    rw [eq] at a
    exact a.trans (left T ht).2.2.2.2.2.symm
  have injV : Set.InjOn Low (↑V : Set (Finset ℤ)) := by
    intro S hs T ht eq
    have a := (right S hs).2.2.2.2.2
    rw [eq] at a
    exact a.trans (right T ht).2.2.2.2.2.symm
  have cover : U.image High ∪ V.image Low ⊆ Ground N \ Y := by
    intro y hy
    rcases Finset.mem_union.mp hy with h|h
    · obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨m,ap,r,l,_⟩ := left S hs
      have top := (high_spec (isAP_nonempty ap)).1
      exact Finset.mem_sdiff.mpr ⟨law.1 S m top,fun hy => free _ hy S m ap r l top⟩
    · obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨m,ap,r,l,_⟩ := right S hs
      have low := (low_spec (isAP_nonempty ap)).1
      exact Finset.mem_sdiff.mpr ⟨law.1 S m low,fun hy => free _ hy S m ap r l low⟩
  have sep : Disjoint (U.image High) (V.image Low) := by
    refine Finset.disjoint_left.mpr ?_
    intro y hu hv
    obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨T,ht,e⟩ := Finset.mem_image.mp hv
    exact ((right T ht).2.2.2.2.1.trans_le (lt.le.trans (left S hs).2.2.2.2.1)).ne e
  have count := Finset.card_le_card cover
  rw [Finset.card_union_of_disjoint sep,Finset.card_image_of_injOn injU,
    Finset.card_image_of_injOn injV] at count
  have total := Finset.card_sdiff_add_card_eq_card ys
  rw [ground_card,yc] at total
  change C.card+U.card+V.card≤N
  omega

private theorem nonunit {t : ℕ}
    {F : Finset (Finset ℤ)} {q : ℤ} (miss : ∀ S∈F, ¬Step S=1)
    (hAP : ∀ S ∈ F, IsAP S) (hsize : ∀ S ∈ F, 4 ≤ S.card)
    (hend : ∀ S ∈ F, Low S = q)
    (hspan : ∀ S ∈ F, High S - Low S ≤ (t : ℤ)) :
    F.card+t ≤ EndpointCount t+2 := by
  let X := {S // S ∈ F}
  let f (S : X) : Σ _ : ℕ, ℕ := ⟨Step S.val, S.val.card - 1⟩
  have hne : ∀ S ∈ F, S.Nonempty := fun S hS =>
    Finset.card_pos.mp (by have hh := hsize S hS; omega)
  have hdata : ∀ S ∈ F, 0 < Step S ∧
      Step S * (S.card - 1) ≤ t := by
    intro S hS
    obtain ⟨hd, p, hp⟩ := actual_step (hAP S hS)
    have hs : High S - Low S = (Step S : ℤ) * ((S.card : ℤ) - 1) := by
      simpa only [High, Low, dite_eq_left (hne S hS)] using apAt_span_eq hp (hne S hS)
    have hm : ((Step S * (S.card - 1) : ℕ) : ℤ) ≤ t := by
      rw [Nat.cast_mul, Nat.cast_sub (by have hh := hsize S hS; omega : 1 ≤ S.card),
        Nat.cast_one]
      rw [← hs]
      exact hspan S hS
    exact ⟨hd, by exact_mod_cast hm⟩
  let one : ℕ → Σ _ : ℕ, ℕ := fun k => ⟨1,k⟩
  let A := (Finset.Icc 3 t).image one
  have hmaps : Set.MapsTo f (Finset.univ : Finset X) (EndpointParameters t \ A : Finset _) := by
    intro S _hS
    have hd := (hdata S.val S.property).1
    have hm := (hdata S.val S.property).2
    have hk : 3 ≤ S.val.card - 1 := by have hh := hsize S.val S.property; omega
    have hdle : Step S.val ≤ t := by
      have hh := Nat.mul_le_mul_left (Step S.val) (show 1 ≤ S.val.card - 1 by omega)
      simp only [Nat.mul_one] at hh
      exact hh.trans hm
    have hkle : S.val.card - 1 ≤ t / Step S.val :=
      (Nat.le_div_iff_mul_le hd).mpr (by simpa only [Nat.mul_comm] using hm)
    refine Finset.mem_sdiff.mpr ⟨?_,?_⟩
    · exact Finset.mem_sigma.mpr
        ⟨Finset.mem_Icc.mpr ⟨hd, hdle⟩, Finset.mem_Icc.mpr ⟨hk, hkle⟩⟩
    · intro hit
      obtain ⟨k,_,e⟩ := Finset.mem_image.mp hit
      exact miss S.val S.property (congrArg Sigma.fst e.symm)
  have hinj : Function.Injective f := by
    intro S T he
    have hd : Step S.val = Step T.val := congrArg Sigma.fst he
    have hk' : S.val.card - 1 = T.val.card - 1 := congrArg Sigma.snd he
    have hk : S.val.card = T.val.card := by
      have hS := hsize S.val S.property
      have hT := hsize T.val T.property
      omega
    obtain ⟨_, p, hp⟩ := actual_step (hAP S.val S.property)
    obtain ⟨_, r, hr⟩ := actual_step (hAP T.val T.property)
    have hs : High S.val - Low S.val = (Step S.val : ℤ) * ((S.val.card : ℤ) - 1) := by
      simpa only [High, Low, dite_eq_left (hne S.val S.property)] using
        apAt_span_eq hp (hne S.val S.property)
    have ht : High T.val - Low T.val = (Step T.val : ℤ) * ((T.val.card : ℤ) - 1) := by
      simpa only [High, Low, dite_eq_left (hne T.val T.property)] using
        apAt_span_eq hr (hne T.val T.property)
    have hS := hend S.val S.property
    have hT := hend T.val T.property
    rw [hd, hk] at hs
    have heq : Low S.val = Low T.val ∧ High S.val = High T.val := by
      constructor <;> omega
    apply Subtype.ext
    exact same_step_equal_of_endpoints (hne S.val S.property) (hne T.val T.property)
      hp (by simpa only [hd] using hr) heq.1 heq.2
  have hh := Finset.card_le_card_of_injOn f hmaps hinj.injOn
  have incl : A⊆EndpointParameters t := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨l,u⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,by change 1≤t; omega⟩,
      Finset.mem_Icc.mpr ⟨l,by simpa [one] using u⟩⟩
  have card := Finset.card_sdiff_add_card_eq_card incl
  have inj : Function.Injective one := fun _ _ e => congrArg Sigma.snd e
  dsimp only [A] at card hh
  rw [endpoint_parameters_card,Finset.card_image_of_injective _ inj,Nat.card_Icc] at card
  rw [Finset.card_univ,Fintype.card_coe] at hh
  omega

private theorem low {N c : ℕ} {F : Finset (Finset ℤ)}
    (law : Legal (Ground N) F) (le : c≤N) :
    ((LowCut F (c:ℤ)).filter fun S => ¬Step S=1).card+(N-c) ≤ EndpointCount (N-c)+2 := by
  have data (S) (hs : S∈(LowCut F (c:ℤ)).filter fun S => ¬Step S=1) :=
    actual_large_AP_member (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1
  apply nonunit (q:=(c:ℤ)) (fun _ hs => (Finset.mem_filter.mp hs).2)
    (fun S hs => (data S hs).2.1) (fun S hs => (data S hs).2.2)
    (fun _ hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2)
  intro S hs
  have top := (mem_ground N _).mp (law.1 S (data S hs).1 (high_spec (isAP_nonempty (data S hs).2.1)).1)
  have first : Low S=c := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
  omega

/-- With fixed nonunit stride d the left endpoint is c minus a positive
multiple of d. Include the missing unit term explicitly in the sum. -/
private theorem high {N c L : ℕ} {G : Finset (Finset ℤ)} (law : Legal (Ground N) G)
    (lt : c<L) (hit : ∀ S∈HighCut G (c:ℤ) (L:ℤ), (c:ℤ)∈S) :
    (((HighCut G (c:ℤ) (L:ℤ)).filter fun S => ¬Step S=1).card:ℝ)+c ≤
      (c:ℝ)*(∑ d∈(L-c).divisors, 1/(d:ℝ)) := by
  let A := (HighCut G (c:ℤ) (L:ℤ)).filter fun S => ¬Step S=1
  have data (S) (hs : S∈A) : S∈G ∧ IsAP S ∧ (c:ℤ)∈S ∧ High S=L ∧ Low S<c := by
    have h := (Finset.mem_filter.mp hs).1
    obtain ⟨h',last⟩ := Finset.mem_filter.mp h
    obtain ⟨big,ne⟩ := Finset.mem_filter.mp h'
    obtain ⟨m,ap,_⟩ := actual_large_AP_member big
    exact ⟨m,ap,hit S h,last,lt_of_le_of_ne ((low_spec (isAP_nonempty ap)).2 c (hit S h)) ne⟩
  have maps : Set.MapsTo Step A ((L-c).divisors) := by
    intro S hs
    obtain ⟨_,ap,root,last,_⟩ := data S hs
    obtain ⟨_,_,p⟩ := actual_step ap
    have dv := apAt_dvd_sub p root (high_spec (isAP_nonempty ap)).1
    rw [last,←Nat.cast_sub lt.le] at dv
    exact Nat.mem_divisors.mpr ⟨by exact_mod_cast dv,by omega⟩
  have one (d : ℕ) (mem : d∈(L-c).divisors) :
      ((A.filter fun S => Step S=d).card:ℝ)+(if d=1 then (c:ℝ) else 0) ≤ (c:ℝ)*(1/(d:ℝ)) := by
    by_cases unit : d=1
    · subst d
      have empty : (A.filter fun S => Step S=1)=∅ := by
        ext S
        simp [A]
      simp [empty]
    rw [if_neg unit,add_zero]
    let U := A.filter fun S => Step S=d
    have pos : 0<d := Nat.pos_of_mem_divisors mem
    let f (S : Finset ℤ) := (c-(Low S).toNat)/d
    have ends (S) (hs : S∈U) : S.Nonempty ∧ (∃ p, APAt d p S) ∧ High S=L ∧
        1≤Low S ∧ Low S<c ∧ f S*d=c-(Low S).toNat := by
      obtain ⟨ha,e⟩ := Finset.mem_filter.mp hs
      obtain ⟨m,ap,root,last,le⟩ := data S ha
      have ne := isAP_nonempty ap
      obtain ⟨_,p,atp⟩ := actual_step ap
      rw [e] at atp
      have h := (low_spec ne).1
      have lo := (mem_ground N _).mp (law.1 S m h)
      have dv := apAt_dvd_sub atp h root
      rw [show (c:ℤ)-Low S=((c-(Low S).toNat:ℕ):ℤ) by omega] at dv
      exact ⟨ne,⟨p,atp⟩,last,lo.1,le,Nat.div_mul_cancel (by exact_mod_cast dv)⟩
    have into : Set.MapsTo f U (Finset.Icc 1 (c/d)) := by
      intro S hs
      obtain ⟨_,_,_,lo,le,h⟩ := ends S hs
      refine Finset.mem_Icc.mpr ⟨?_,(Nat.le_div_iff_mul_le pos).mpr (by omega)⟩
      by_contra! zero
      rw [show f S=0 by omega,zero_mul] at h
      omega
    have inj : Set.InjOn f (↑U : Set (Finset ℤ)) := by
      intro S hs T ht eq
      obtain ⟨sn,⟨_,sp⟩,sl,sm,ss,e⟩ := ends S hs
      obtain ⟨tn,⟨_,tp⟩,tl,tm,ts,t⟩ := ends T ht
      rw [eq] at e
      exact same_step_equal_of_endpoints sn tn sp tp (by omega) (sl.trans tl.symm)
    have bound : U.card ≤ c/d := by simpa using Finset.card_le_card_of_injOn f into inj
    rw [←mul_div_assoc,mul_one]
    apply (le_div_iff₀ (by positivity : (0:ℝ)<d)).mpr
    exact_mod_cast (Nat.le_div_iff_mul_le pos).mp bound
  have cost := Finset.sum_le_sum one
  have unit : 1∈(L-c).divisors := Nat.one_mem_divisors.mpr (by omega)
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos unit,←Nat.cast_sum,
    ←Finset.card_eq_sum_card_fiberwise maps,←Finset.mul_sum] at cost
  exact cost

/-- Count the witnesses and both endpoint cuts in one budget. -/
theorem charge {N c L : ℕ} {G : Finset (Finset ℤ)} {P : Finset ℤ}
    (law : Legal (Ground N) G) (lt : c<L) (le : c≤N) (lim : L≤1120)
    (root : ∀ S∈G,¬IsAP S→(c:ℤ)∈S) (mem : P∈G) (lower : ∀ x∈P,(L:ℤ)≤x)
    (hit : ∀ S∈HighCut G (c:ℤ) (L:ℤ), (c:ℤ)∈S)
    {a : ℝ} (rate : a=24/7 ∨ a=3/2+((L:ℝ)-c)/12) :
    (G.card : ℝ)≤(PreparedCrooked G c L).card+(PreparedAP G c L).card+
      (CrookedMembers G\HighMembers G c L).card+EndpointCount (N-c)+2+c*a+(SmallAP G).card := by
  let D := (HighMembers G c L).filter (fun S => BoundaryWitness S c L)
  have sub : D ⊆ G := fun _ hs =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1).1
  have unit := shared law (show (c:ℤ)<L by exact_mod_cast lt) sub
    (fun S hs => root S (sub hs)
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1).2)
    (fun _ hs => (Finset.mem_filter.mp hs).2) mem lower hit
  let H := (HighCut G (c:ℤ) (L:ℤ)).filter fun S => ¬Step S=1
  have total : G.card ≤ (PreparedCrooked G c L).card + (PreparedAP G c L).card +
      (CrookedMembers G\HighMembers G c L).card + EndpointCount (N-c)+2+(H.card+c)+(SmallAP G).card := by
    have lowPay := low law le
    have hp := Finset.card_sdiff_add_card_eq_card (show HighMembers G c L ⊆ CrookedMembers G from Finset.filter_subset _ _)
    have hq := Finset.card_filter_add_card_filter_not (s := HighMembers G c L) (fun S => BoundaryWitness S c L)
    change D.card + (PreparedCrooked G c L).card = (HighMembers G c L).card at hq
    obtain ⟨h1,h2,h3⟩ := actual_AP_filter_partitions G c L
    have h4 := actual_progression_crooked_partition G
    have h5 := Finset.card_filter_add_card_filter_not (s := LowCut G c) (fun S => Step S=1)
    have h6 := Finset.card_filter_add_card_filter_not (s := HighCut G c L) (fun S => Step S=1)
    unfold H
    omega
  have cap : (∑ d∈(L-c).divisors, 1/(d:ℝ))≤a := by
    rcases rate with rfl|rfl
    · exact SpikeSigma.uniform (by omega) (by omega)
    · have lin := SpikeSigma.linear (g:=L-c) (by omega) (by omega)
      rwa [Nat.cast_sub lt.le] at lin
  have pay : (H.card:ℝ)+c≤(c:ℝ)*a :=
    (high law lt hit).trans (mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg _))
  exact le_trans (Nat.cast_le.mpr total) (by push_cast; linarith only [pay])

#print axioms charge
end
end JSP233.FusionBoundary
