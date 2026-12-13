module

public import Erdos272.Counting.CrossRootGap

@[expose] public section
namespace JSP233.DescentWitness
open StarCompletion LongTerminal35 WitnessInterval43 APGeometry RestrictedWitness44
open ResidueRoot47 DenseDeletion40 HarmonicAbel29 ResiduePool46 NonIntervalAP47
open Straddling47 OneSided47 RootedIntervals46
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

def proper (n : ℕ) := (n.divisors.erase 1).erase n

theorem price (n : ℕ) : (proper n).card^2+4*n.divisors.card≤n.divisors.card^2+4 := by
  by_cases z : n=0
  · simp [z,proper]
  by_cases one : n=1
  · simp [one,proper]
  have h : n∈n.divisors.erase 1 := Finset.mem_erase.mpr ⟨one,Nat.mem_divisors.mpr ⟨dvd_refl n,z⟩⟩
  have l := Finset.card_erase_add_one h
  have r := Finset.card_erase_add_one (show 1∈n.divisors from Nat.mem_divisors.mpr ⟨one_dvd _,z⟩)
  unfold proper
  rw [←r,←l]
  exact le_of_eq (by ring)

private theorem incomparable {S : Finset ℤ} {c p : ℤ} {d e : ℕ} (pos : 0<d)
    (code : IncompatibleCode S c p d e) : ¬d∣e := by
  intro div
  have ap : IsAP (Segment c p d) := by
    refine ⟨d,c,by exact_mod_cast pos,min c p,max c p,?_,?_⟩
    · intro x; simp [Segment,and_assoc]
    · simp [Segment]
  apply code.2.2
  refine ⟨_,ap,Finset.union_subset (Finset.Subset.refl _) ?_,code.1⟩
  intro x hx
  obtain ⟨seg,m⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨seg,dvd_trans (by exact_mod_cast div : (d:ℤ)∣e) m⟩

def fee (Ω : Finset ℤ) (c : ℤ) := (∑ q∈Ω,(proper (Distance c q)).card^2)/2+
  2*∑ q∈Ω,(Distance c q).divisors.card

/-- Both divisors of an incompatible trace are proper and nonunit. Both orders of the
code are private, so we can inject two copies of the family. -/
theorem ordered {Ω : Finset ℤ} {F : Finset (Finset ℤ)}
    {c : ℤ} (hF : Legal Ω F) (hc : ∀ S∈F,c∈S)
    (p : {S // S∈F}→ℤ) (hp : ∀ S,p S∈S.val ∧ p S≠c)
    (hcover : ∀ S,AllCovered S.val c (p S)) (hbad : ∀ S,¬IsAP (Trace S.val c (p S))) :
    2*F.card≤∑ q∈Ω,(proper (Distance c q)).card^2 := by
  let X := {S // S∈F}
  have hex : ∀ S:X,∃ d e:ℕ,0<d ∧ 0<e ∧ d∣Distance c (p S) ∧
      e∣Distance c (p S) ∧ IncompatibleCode S.val c (p S) d e :=
    fun S=>actual_incompatible_trace_code (hc S.val S.property) (hcover S) (hbad S)
  choose d e hd hepos hdd hed hcode using hex
  let U : Finset (Σ _ : ℤ,ℕ×ℕ) := Ω.sigma (fun q=>(proper (Distance c q)).product (proper (Distance c q)))
  have l (S : X) := incomparable (hd S) (hcode S)
  have r (S : X) : ¬e S∣d S := by
    apply incomparable (hepos S) (S:=S.val) (c:=c) (p:=p S)
    exact ⟨(hcode S).2.1,(hcode S).1,by rw [Finset.union_comm]; exact (hcode S).2.2⟩
  have ne (S : X) : d S≠e S := fun h => l S (dvd_of_eq h)
  let f : Bool×X→(Σ _ : ℤ,ℕ×ℕ) := fun (b,S) =>
    ⟨p S,if b then (d S,e S) else (e S,d S)⟩
  have hm : Set.MapsTo f (↑(Finset.univ:Finset (Bool×X)):Set (Bool×X)) U := by
    rintro ⟨b,S⟩ _
    have hdist : Distance c (p S)≠0 := Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr (hp S).2)
    have dm : d S∈proper (Distance c (p S)) := Finset.mem_erase.mpr
      ⟨fun h => r S ((hed S).trans (dvd_of_eq h.symm)),Finset.mem_erase.mpr
        ⟨fun h => l S (by rw [h]; exact one_dvd _),Nat.mem_divisors.mpr ⟨hdd S,hdist⟩⟩⟩
    have em : e S∈proper (Distance c (p S)) := Finset.mem_erase.mpr
      ⟨fun h => l S ((hdd S).trans (dvd_of_eq h.symm)),Finset.mem_erase.mpr
        ⟨fun h => r S (by rw [h]; exact one_dvd _),Nat.mem_divisors.mpr ⟨hed S,hdist⟩⟩⟩
    refine Finset.mem_sigma.mpr ⟨hF.1 S.val S.property (hp S).1,?_⟩
    cases b
    · exact Finset.mem_product.mpr ⟨em,dm⟩
    · exact Finset.mem_product.mpr ⟨dm,em⟩
  have hi : Function.Injective f := by
    rintro ⟨b,S⟩ ⟨a,T⟩ heq
    have hpST : p S=p T := congrArg Sigma.fst heq
    have eq : (if b then (d S,e S) else (e S,d S))=(if a then (d T,e T) else (e T,d T)) :=
      congrArg (fun q:Σ _:ℤ,ℕ×ℕ=>q.2) heq
    have same : S=T := by
      apply Subtype.ext
      apply actual_trace_code_private hF S.property T.property (hcode S)
      all_goals
        cases b <;> cases a <;> simp only [Bool.false_eq_true,ite_false,ite_true,Prod.mk.injEq] at eq
        all_goals
          rw [hpST]
          first | rw [eq.1]; exact (hcode T).1
                | rw [eq.1]; exact (hcode T).2.1
                | rw [eq.2]; exact (hcode T).1
                | rw [eq.2]; exact (hcode T).2.1
    subst T
    cases b <;> cases a <;> simp [ne S,Ne.symm (ne S)] at eq ⊢
  have hh := Finset.card_le_card_of_injOn f hm hi.injOn
  simpa [X,U,Finset.card_sigma,Finset.card_product,pow_two] using hh

theorem trace_count {Ω : Finset ℤ} {F : Finset (Finset ℤ)}
    (c : ℤ) (P : Finset ℤ) (hF : Legal Ω F) :
    2*(CrookedTraceBad F c P).card≤∑ q∈Ω,(proper (Distance c q)).card^2 := by
  let C := CrookedTraceBad F c P
  have hCF : C⊆F := fun S hS=>(Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1
  have hlegal : Legal Ω C := ⟨fun S hS=>hF.1 S (hCF hS),
    fun S hS T hT he=>hF.2 S (hCF hS) T (hCF hT) he⟩
  apply ordered hlegal
    (fun S hS=>(Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2.1)
    (fun S=>Anchor S.val c P)
  · intro S
    have ha := Finset.mem_inter.mp (actual_bad_anchor_mem (Finset.mem_filter.mp S.property).1)
    exact ⟨(Finset.mem_erase.mp ha.1).2,(Finset.mem_erase.mp ha.1).1⟩
  · intro S
    exact actual_bad_anchor_covered (Finset.mem_filter.mp S.property).1
  · intro S
    exact (Finset.mem_filter.mp S.property).2

theorem bad_count {Ω : Finset ℤ} {F : Finset (Finset ℤ)}
    (c : ℤ) (P : Finset ℤ) (hF : Legal Ω F) :
    (BadMembers F c P).card≤fee Ω c := by
  have hC := trace_count c P hF
  have hA := actual_restricted_bad_AP_trace_bound c P hF
  have hp := actual_bad_trace_partition F c P
  dsimp only [fee]
  omega

theorem interval_budget {Ω : Finset ℤ} {F : Finset (Finset ℤ)}
    (c : ℤ) (P : Finset ℤ) (hF : Legal Ω F)
    (hc : ∀ S∈F,¬IsAP S → c∈S)
    (hmet : ∀ S∈F,¬IsAP S → (S.erase c∩P).Nonempty) :
    ∃ u v:ℤ,SupportedEnvelope F c u v ∧
      (PrivatePairExistence.CrookedMembers F).card+(StraddledIntervals F c).card≤
        (IntervalPool Ω c u v P).card+fee Ω c := by
  obtain ⟨u,v,hE,hcount⟩ := actual_meeting_crooked_interval_budget c P hF
  have hb := bad_count c P hF
  have hp := actual_crooked_good_bad_partition F c P hc hmet
  exact ⟨u,v,hE,by omega⟩

theorem avoider_budget {Ω : Finset ℤ} {F : Finset (Finset ℤ)}
    (c : ℤ) (P : Finset ℤ) (hF : Legal Ω F) (hP : P∈F) (hcP : c∉P)
    (hc : ∀ S∈F,¬IsAP S → c∈S) :
    ∃ u v:ℤ,SupportedEnvelope F c u v ∧
      (PrivatePairExistence.CrookedMembers F).card+(StraddledIntervals F c).card≤
        (IntervalPool Ω c u v P).card+fee Ω c := by
  exact interval_budget c P hF hc
    (fun S hS hbad=>actual_avoider_meets_erase hF hS hP (hc S hS hbad) hcP)

theorem residue_count {N k : ℕ} {F : Finset (Finset ℤ)} {c : ℤ}
    (hF : Legal (Ground N) F) (hroot : Rooted F c)
    (hmet : ∀ S∈F,(S∩Outside (Ground N) c k).Nonempty) :
    F.card≤(MeetingPool (Ground N) c (Outside (Ground N) c k)).card+2*N+
      fee (Ground N) c := by
  let Good := fun S:Finset ℤ=>IsAP S ∨
    ∃ Q,IntrinsicPair c S Q ∧ ¬Disjoint Q (Outside (Ground N) c k)
  let G := F.filter Good
  let B := F.filter (fun S=>¬Good S)
  have hGF : G⊆F := Finset.filter_subset _ _
  have hLG : Legal (Ground N) G := ⟨fun S hS=>hF.1 S (hGF hS),
    fun S hS T hT hn=>hF.2 S (hGF hS) T (hGF hT) hn⟩
  have hGgood : ∀ S∈G,¬IsAP S→
      ∃ Q,IntrinsicPair c S Q ∧ ¬Disjoint Q (Outside (Ground N) c k) := by
    intro S hS hn
    rcases (Finset.mem_filter.mp hS).2 with hAP|hw
    · exact False.elim (hn hAP)
    · exact hw
  have hGcard := actual_good_rooted_residue_count hLG
    (fun S hS=>hroot S (hGF hS)) (fun S hS=>hmet S (hGF hS)) hGgood
  have hBsub : B⊆BadMembers F c (Outside (Ground N) c k) := by
    intro S hS
    obtain ⟨hSF,hn⟩ := Finset.mem_filter.mp hS
    have hbad : ¬IsAP S := fun ha=>hn (Or.inl ha)
    obtain ⟨x,hx⟩ := hmet S hSF
    obtain ⟨hxS,hxP⟩ := Finset.mem_inter.mp hx
    have hxc : x≠c := by
      intro he
      apply (Finset.mem_filter.mp hxP).2
      simp [he]
    refine Finset.mem_filter.mpr ⟨hSF,hroot S hSF,hbad,
      ⟨x,Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hxc,hxS⟩,hxP⟩⟩,?_⟩
    intro Q hQ
    by_contra hdis
    exact hn (Or.inr ⟨Q,hQ,hdis⟩)
  have hBcard := (Finset.card_le_card hBsub).trans
    (bad_count c (Outside (Ground N) c k) hF)
  have hpart := Finset.card_filter_add_card_filter_not (s:=F) Good
  change G.card+B.card=F.card at hpart
  omega

theorem sparse_rooted {N : ℕ} {F : Finset (Finset ℤ)} {c a k : ℤ} {P : Finset ℤ}
    (hN : 6 ≤ N) {e : ℝ} (cap : (fee (Ground N) c : ℝ) ≤ e*N) (hcN : c ∈ Ground N)
    (hF : Legal (Ground N) F) (hP : P ∈ F) (hcP : c ∉ P)
    (hc : ∀ S ∈ F, ¬IsAP S → c ∈ S) (hk : 3 ≤ k) (hAP : APAt k a P) :
    ((PrivatePairExistence.CrookedMembers F).card : ℝ)+(RootedIntervals F c).card ≤
      5*(N : ℝ)^2/18+(e+5)*N := by
  obtain ⟨u, v, hE, hj⟩ := avoider_budget c P hF hP hcP hc
  have hr : ((PrivatePairExistence.CrookedMembers F).card : ℝ)+(StraddledIntervals F c).card ≤
      (IntervalPool (Ground N) c u v P).card+(fee (Ground N) c : ℝ) := by
    exact_mod_cast hj
  obtain ⟨hu, huc, hcv, hv⟩ := actual_supported_envelope_ground hcN hF hE
  obtain ⟨_hk, lo, hi, hm⟩ := hAP
  have hp := actual_interval_pool_sparse_residue (by omega : 6 ≤ N) hcN (hF.1 P hP)
    hcP hu huc hcv hv hk (fun x hx => ((hm x).mp hx).2.2)
  have hb : ((RootedIntervals F c).card : ℝ) ≤ (StraddledIntervals F c).card+2*N := by
    exact_mod_cast actual_legal_rooted_intervals_card_le N F c hF
  nlinarith only [hr, hp, hb, cap]

theorem two_step {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ}
    (_hN : 6 ≤ N) {e : ℝ} (cap : (fee (Ground N) c : ℝ) ≤ e*N) (_hcN : c∈Ground N) (hF : Legal (Ground N) F)
    (hroot : ∀ S∈F,¬IsAP S→c∈S)
    (hcross : ∀ S∈F,c∉S→StraddlesRoot c S)
    (hno : ¬LargeStepAvoider F c) (hout : ∃ P∈F,c∉P) :
    (F.card:ℝ)≤7*(N:ℝ)^2/16+(e+3)*N+1 := by
  obtain ⟨hdata,hO⟩ := actual_no_large_step_budget hF hroot hcross hno
  obtain ⟨P,hPF,hcP⟩ := hout
  have hPA : P∈Avoiders F c := Finset.mem_filter.mpr ⟨hPF,hcP⟩
  have hPP : P⊆OppositeParity N c := (hdata P hPA).2.2
  let R := RootPart F c
  have hRF : R⊆F := Finset.filter_subset _ _
  have hlegalR : Legal (Ground N) R :=
    ⟨fun S hS=>hF.1 S (hRF hS),fun S hS T hT hn=>hF.2 S (hRF hS) T (hRF hT) hn⟩
  have hrootR : Rooted R c := fun S hS=>(Finset.mem_filter.mp hS).2
  have hmet : ∀ S∈R,(S∩OppositeParity N c).Nonempty := by
    intro S hS
    have hcS := hrootR S hS
    have hSP : S≠P := by intro he; exact hcP (he ▸ hcS)
    obtain ⟨x,hx⟩ := isAP_nonempty (hF.2 S (hRF hS) P hPF hSP)
    obtain ⟨hxS,hxP⟩ := Finset.mem_inter.mp hx
    exact ⟨x,Finset.mem_inter.mpr ⟨hxS,hPP hxP⟩⟩
  have hm : ∀ S ∈ R, (S ∩ ResidueRoot47.Outside (Ground N) c 2).Nonempty := by
    simpa only [ResidueRoot47.Outside, OppositeParity, Nat.cast_ofNat] using hmet
  have hr := residue_count hlegalR hrootR hm
  have hrR : (R.card : ℝ) ≤ (ResidueRoot47.MeetingPool (Ground N) c
      (ResidueRoot47.Outside (Ground N) c 2)).card+2*N+(fee (Ground N) c : ℝ) := by
    exact_mod_cast hr
  have hp : ((ResidueRoot47.MeetingPool (Ground N) c (ResidueRoot47.Outside (Ground N) c 2)).card : ℝ) ≤
      3*(N : ℝ)^2/8+(N : ℝ)/2 := by
    have parity : ResidueRoot47.Outside (Ground N) c 2 = OppositeParity N c := by
      ext x
      simp only [ResidueRoot47.Outside, OppositeParity, Finset.mem_filter, Nat.cast_ofNat]
    rw [parity]
    exact actual_opposite_parity_pool N c
  have hR : (R.card : ℝ) ≤ 3*(N : ℝ)^2/8+(5/2 : ℝ)*N+e*N := by
    nlinarith only [hrR, hp, cap]
  have hpart : (R.card:ℝ)+(Avoiders F c).card=F.card := by
    exact_mod_cast root_avoider_card_partition F c
  nlinarith only [hR,hO,hpart]

#print axioms sparse_rooted
#print axioms two_step
end
end JSP233.DescentWitness
