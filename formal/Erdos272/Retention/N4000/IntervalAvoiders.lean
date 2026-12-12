module

public import Erdos272.Retention.N4000.IntervalRoot

@[expose] public section

namespace JSP233.IntervalAvoiders
open StarCompletion APGeometry PrivatePairExistence DenseDeletion40 IntrinsicTriples208
open PureSource208 SourceBridge208 CoreUnionSource200000 MixedCore200000
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

theorem pool {N : ℕ} {S : Finset ℤ} (hi : N ≤ 2^18) (hS : S ⊆ Ground N)
    (bad : ¬IsAP S) (large : 320 ≤ S.card) : 60*(S.card : ℝ)^2/240 ≤ (Pool S).card := by
  have two : 2 ≤ S.card := by omega
  have sN : S.card ≤ N := by simpa only [ground_card] using Finset.card_le_card hS
  have maxle := maxAPSize_le_card S
  have split : MaxAPSize S + Defect S = S.card := by unfold Defect; omega
  have pos := crooked_defect_positive two bad
  let k := (51*S.card+99)/100
  have ks : 51*S.card ≤ 100*k := by dsimp [k]; omega
  by_cases big : k ≤ Defect S
  · have h := (DensePool158375.physical_quadratic (s := S.card) (e := k)
        (by dsimp [k]; omega)).trans (actual_source_of_defect two big)
    have hR : (k : ℝ)*(k+1) ≤ (Pool S).card := by exact_mod_cast h
    have ksR : 51*(S.card : ℝ) ≤ 100*k := by exact_mod_cast ks
    have square := pow_le_pow_left₀ (by positivity : (0:ℝ)≤51*S.card) ksR 2
    nlinarith only [hR,square,Nat.cast_nonneg (α := ℝ) k]
  · let a := MaxAPSize S
    have aN : a ≤ 2^18 := maxle.trans (sN.trans hi)
    have ha : 156 ≤ a := by dsimp [a,k] at *; omega
    have half : 49*S.card ≤ 100*a := by dsimp [a,k] at *; omega
    have haR : (156 : ℝ) ≤ a := by exact_mod_cast ha
    have factor := mul_le_mul_of_nonneg_right haR (Nat.cast_nonneg (α := ℝ) a)
    have u := AnalyticCore180000.unit_large aN
    have sourced := actual_union_core_source (S := S) two
    by_cases few : Defect S ≤ 2
    · have close : S.card ≤ a+2 := by dsimp [a]; omega
      have cr : (S.card : ℝ) ≤ a+2 := by exact_mod_cast close
      have ha' : (318 : ℝ) ≤ a := by exact_mod_cast (show 318 ≤ a by omega)
      have factor' := mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg (α := ℝ) a)
      have price : 60*((a : ℝ)+2)^2/240 ≤ UnitBound a := by nlinarith only [u,factor',ha']
      have sq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) S.card) cr 2
      have paid : UnitBound a ≤ (Pool S).card :=
        (show UnitBound a ≤ Defect S*UnitBound a by
          simpa only [one_mul] using Nat.mul_le_mul_right (UnitBound a) pos).trans sourced
      have pr : (UnitBound a : ℝ) ≤ (Pool S).card := by exact_mod_cast paid
      linarith only [sq,price,pr]
    · by_cases mid : Defect S≤4
      · have close : (S.card:ℝ)≤a+4 := by exact_mod_cast (show S.card≤a+4 by dsimp [a]; omega)
        have pr : 2*(UnitBound a:ℝ)≤(Pool S).card := by
          exact_mod_cast (Nat.mul_le_mul_right _ (by omega : 2≤Defect S)).trans sourced
        have sq := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) S.card) close 2
        nlinarith only [sq,pr,u,factor,haR]
      have cr : 49*(S.card : ℝ) ≤ 100*a := by exact_mod_cast half
      have sq := pow_le_pow_left₀ (by positivity : (0:ℝ)≤49*S.card) cr 2
      have paid : 5*UnitBound a ≤ (Pool S).card :=
        (Nat.mul_le_mul_right (UnitBound a) (by omega : 5 ≤ Defect S)).trans sourced
      have pr : 5*(UnitBound a : ℝ) ≤ (Pool S).card := by exact_mod_cast paid
      have price : 11*(a : ℝ)^2/50 ≤ UnitBound a := by nlinarith only [u,factor,haR]
      nlinarith only [sq,price,pr,haR]


open SieveConstants88404

/-- In a near-extremal family the minimum size of a crooked avoider controls
both the rooted count and the price paid by every avoider. -/
theorem actual_eight_of_min {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ}
    (lo : 4000 ≤ N) (hi : N < 2^15) (hc : c ∈ Ground N)
    (hF : Legal (Ground N) F) (near : B N ≤ F.card)
    (large : ∀ S ∈ CrookedMembers F, c ∉ S → 350 ≤ S.card) :
    ((CrookedMembers F).filter (fun S => c ∉ S)).card ≤ 8*N := by
  let H := CrookedMembers F
  let E := H.filter (fun S => c ∉ S)
  change E.card ≤ 8*N
  by_contra many
  have ne : E.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨T,hT,minimal⟩ := Finset.exists_min_image E Finset.card ne
  have sub : H ⊆ F := Finset.filter_subset _ _
  have esub : E ⊆ F := (Finset.filter_subset _ _).trans sub
  have miss := (Finset.mem_filter.mp hT).2
  have proper : T ⊂ Ground N := Finset.ssubset_iff_subset_ne.mpr
    ⟨hF.1 T (esub hT),fun he => miss (he ▸ hc)⟩
  have sz : T.card < N := by simpa only [ground_card] using Finset.card_lt_card proper
  let s : ℝ := T.card
  let n : ℝ := N
  have nlo : (4000 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast lo
  have nhi : n ≤ 32767 := by dsimp only [n]; exact_mod_cast (show N ≤ 32767 by omega)
  have sl : (350 : ℝ) ≤ s := by
    dsimp only [s]
    exact_mod_cast large T (Finset.mem_filter.mp hT).1 miss
  have er : 8*n ≤ (E.card : ℝ) := by dsimp only [n]; exact_mod_cast (show 8*N ≤ E.card by omega)
  have mass : (E.card : ℝ)*(60*s^2/240) ≤ ∑ S ∈ F, ((Pool S).card : ℝ) := calc
    _ = ∑ _S ∈ E, (60*s^2/240) := by simp
    _ ≤ ∑ S ∈ E, ((Pool S).card : ℝ) := by
      apply Finset.sum_le_sum
      intro S hS
      have hs : s ≤ (S.card : ℝ) := by dsimp only [s]; exact_mod_cast minimal S hS
      have comp := pow_le_pow_left₀ (by linarith only [sl] : 0 ≤ s) hs 2
      have big := large S (Finset.mem_filter.mp hS).1 (Finset.mem_filter.mp hS).2
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left comp (by norm_num : (0:ℝ)≤60)) (by norm_num)).trans
        (pool (by omega : N ≤ 2^18) (hF.1 S (esub hS))
          (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2 (by omega))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg esub (fun _ _ _ => by positivity)
  have quad := MixedOmitter20258.actual_quadratic (by omega : 2 ≤ N) hF (esub hT) miss sz
  change ((RootPart H c).card : ℝ) ≤ s*n-(s^2+3*s)/2 at quad
  have high := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 350) sl 2
  have coeff : 0 ≤ 60*s^2/180-n := by linarith only [high,nhi]
  have product := mul_nonneg (sub_nonneg.mpr er) coeff
  have np : 0 < n := by linarith only [nlo]
  have pay : (E.card : ℝ)-8*n+(8/3)*s^2 ≤
      6*(∑ S ∈ F, ((Pool S).card : ℝ))/((9/2)*n) := by
    apply (le_div_iff₀ (by positivity : 0 < (9/2)*n)).mpr
    nlinarith only [mass,product]
  have bound := ScaledShadow20258.actual (by omega : 1000 ≤ N) (by omega) (by norm_num : (3:ℝ)≤9/2) hF
  have coeff : Alpha 1/(9/2)+(9/2 : ℝ)^2/(432*(Alpha 1)^2) ≤ 253/1000 := by
    rw [alpha_one]; norm_num
  have scaled := mul_le_mul_of_nonneg_right coeff (sq_nonneg (N:ℝ))
  have joint : ((F.filter IsAP).card : ℝ) + 6*(1/((9/2)*N))*(∑ S ∈ F, ((Pool S).card : ℝ)) ≤
      (129/800+253/1000 : ℝ)*(N : ℝ)^2+13*N := by
    nlinarith only [bound,scaled,Nat.cast_nonneg (α := ℝ) N]
  change ((F.filter IsAP).card : ℝ)+6*(1/((9/2)*n))*(∑ S ∈ F, ((Pool S).card : ℝ)) ≤
    (129/800+253/1000)*n^2+13*n at joint
  rw [show 6*(1/((9/2)*n))*(∑ S ∈ F, ((Pool S).card : ℝ)) =
    6*(∑ S ∈ F, ((Pool S).card : ℝ))/((9/2)*n) by ring] at joint
  have part : (RootPart H c).card+E.card=H.card := Finset.card_filter_add_card_filter_not _
  have total : (F.filter IsAP).card+H.card=F.card := Finset.card_filter_add_card_filter_not _
  have partR : ((RootPart H c).card : ℝ)+E.card=H.card := by exact_mod_cast part
  have totalR : ((F.filter IsAP).card : ℝ)+H.card=F.card := by exact_mod_cast total
  have lower : (N.choose 2 : ℝ) ≤ F.card := by
    exact_mod_cast (show N.choose 2 ≤ F.card by unfold B at near; omega)
  rw [Nat.cast_choose_two] at lower
  change n*(n-1)/2 ≤ (F.card : ℝ) at lower
  have nn := mul_le_mul_of_nonneg_right nlo np.le
  nlinarith only [pay,joint,quad,partR,totalR,lower,sq_nonneg (19*s-3*n),nn,np,sl]

theorem actual_eight {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ}
    (lo : 4000 ≤ N) (hi : N < 2^15) (hc : c ∈ Ground N)
    (hF : Legal (Ground N) F) (near : B N ≤ F.card)
    (root : ∀ S ∈ Retained N 12 F, ¬IsAP S → c ∈ S) :
    ((CrookedMembers F).filter (fun S => c ∉ S)).card ≤ 8*N := by
  apply actual_eight_of_min lo hi hc hF near
  intro S hS miss
  obtain ⟨hSF,bad⟩ := Finset.mem_filter.mp hS
  have := IntervalRoot.actual_omitter_size lo (by omega) hF near root hSF miss
  omega

theorem actual_omitted {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ}
    (lo : 4000 ≤ N) (hi : N < 2^15) (hc : c ∈ Ground N)
    (hF : Legal (Ground N) F) (near : B N ≤ F.card)
    (root : ∀ S ∈ Retained N 12 F, ¬IsAP S → c ∈ S) :
    (TerminalDeficit51.OmittedAvoiders N 12 F c).card ≤ 8*N := by
  apply (Finset.card_le_card ?_).trans (actual_eight lo hi hc hF near root)
  intro S hS
  obtain ⟨del,miss⟩ := Finset.mem_filter.mp hS
  obtain ⟨hSF,bad,_⟩ := Finset.mem_filter.mp del
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hSF,bad⟩,miss⟩

#print axioms actual_eight_of_min
#print axioms actual_eight
#print axioms actual_omitted
end
end JSP233.IntervalAvoiders
