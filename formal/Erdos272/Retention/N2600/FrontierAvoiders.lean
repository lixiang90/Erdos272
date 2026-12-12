module

public import Erdos272.Retention.N2600.FrontierRoot

@[expose] public section

namespace JSP233.FrontierAvoiders
open StarCompletion APGeometry PrivatePairExistence DenseDeletion40 IntrinsicTriples208
open PureSource208 SourceBridge208 CoreUnionSource200000 MixedCore200000
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

open SieveConstants88404

/-- In a near-extremal family the minimum size of a crooked avoider controls
both the rooted count and the price paid by every avoider. -/
theorem actual_scaled_of_min {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ}
    (lo : 2600 ≤ N) (hi : N < 2^12) (hc : c ∈ Ground N)
    (hF : Legal (Ground N) F) (near : B N ≤ F.card)
    (large : ∀ S ∈ CrookedMembers F, c ∉ S → 216 ≤ S.card) :
    ((CrookedMembers F).filter (fun S => c ∉ S)).card ≤ 33*N/4 := by
  let H := CrookedMembers F
  let E := H.filter (fun S => c ∉ S)
  change E.card ≤ 33*N/4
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
  have nlo : (2600 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast lo
  have nhi : n ≤ 4095 := by dsimp only [n]; exact_mod_cast (show N ≤ 4095 by omega)
  have sl : (216 : ℝ) ≤ s := by
    dsimp only [s]
    exact_mod_cast large T (Finset.mem_filter.mp hT).1 miss
  have er : (33/4)*n ≤ (E.card : ℝ) := by
    have a : 33*n ≤ 4*(E.card:ℝ) := by dsimp only [n]; exact_mod_cast (show 33*N ≤ 4*E.card by omega)
    linarith only [a]
  have mass : (E.card : ℝ)*(60*s^2/240) ≤ ∑ S ∈ F, ((Pool S).card : ℝ) := calc
    _ = ∑ _S ∈ E, (60*s^2/240) := by simp
    _ ≤ ∑ S ∈ E, ((Pool S).card : ℝ) := by
      apply Finset.sum_le_sum
      intro S hS
      have hs : s ≤ (S.card : ℝ) := by dsimp only [s]; exact_mod_cast minimal S hS
      have comp := pow_le_pow_left₀ (by linarith only [sl] : 0 ≤ s) hs 2
      have big := large S (Finset.mem_filter.mp hS).1 (Finset.mem_filter.mp hS).2
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left comp (by norm_num : (0:ℝ)≤60)) (by norm_num)).trans
        (pool (by omega : N ≤ 2^12) (hF.1 S (esub hS))
          (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2 (by omega))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg esub (fun _ _ _ => by positivity)
  have quad := MixedOmitter20258.actual_quadratic (by omega : 2 ≤ N) hF (esub hT) miss sz
  change ((RootPart H c).card : ℝ) ≤ s*n-(s^2+3*s)/2 at quad
  have high := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 216) sl 2
  have coeff : 0 ≤ 60*s^2/180-n := by linarith only [high,nhi]
  have product := mul_nonneg (sub_nonneg.mpr er) coeff
  have np : 0 < n := by linarith only [nlo]
  have pay : (E.card : ℝ)-(33/4)*n+(11/4)*s^2 ≤
      6*(∑ S ∈ F, ((Pool S).card : ℝ))/((9/2)*n) := by
    apply (le_div_iff₀ (by positivity : 0 < (9/2)*n)).mpr
    nlinarith only [mass,product]
  have bound := ScaledShadow20258.actual (by omega : 1000 ≤ N) (by omega) (by norm_num : (3:ℝ)≤9/2) hF
  have coeff : Alpha 1/(9/2)+(9/2 : ℝ)^2/(432*(Alpha 1)^2) ≤ 25263/100000 := by
    rw [alpha_one]; norm_num
  have scaled := mul_le_mul_of_nonneg_right coeff (sq_nonneg (N:ℝ))
  have joint : ((F.filter IsAP).card : ℝ) + 6*(1/((9/2)*N))*(∑ S ∈ F, ((Pool S).card : ℝ)) ≤
      (129/800+25263/100000 : ℝ)*(N : ℝ)^2+(129/10)*N := by
    nlinarith only [bound,scaled,Nat.cast_nonneg (α := ℝ) N]
  change ((F.filter IsAP).card : ℝ)+6*(1/((9/2)*n))*(∑ S ∈ F, ((Pool S).card : ℝ)) ≤
    (129/800+25263/100000)*n^2+(129/10)*n at joint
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
  nlinarith only [pay,joint,quad,partR,totalR,lower,sq_nonneg (13*s-2*n),nn,np,sl]

theorem actual_scaled {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ}
    (lo : 2600 ≤ N) (hi : N < 2^12) (hc : c ∈ Ground N)
    (hF : Legal (Ground N) F) (near : B N ≤ F.card)
    (root : ∀ S ∈ Retained N 12 F, ¬IsAP S → c ∈ S) :
    ((CrookedMembers F).filter (fun S => c ∉ S)).card ≤ 33*N/4 := by
  apply actual_scaled_of_min lo hi hc hF near
  intro S hS miss
  obtain ⟨hSF,bad⟩ := Finset.mem_filter.mp hS
  have := FrontierRoot.actual_omitter_size lo (by omega) hF near root hSF miss
  omega

theorem actual_omitted {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ}
    (lo : 2600 ≤ N) (hi : N < 2^12) (hc : c ∈ Ground N)
    (hF : Legal (Ground N) F) (near : B N ≤ F.card)
    (root : ∀ S ∈ Retained N 12 F, ¬IsAP S → c ∈ S) :
    (TerminalDeficit51.OmittedAvoiders N 12 F c).card ≤ 33*N/4 := by
  apply (Finset.card_le_card ?_).trans (actual_scaled lo hi hc hF near root)
  intro S hS
  obtain ⟨del,miss⟩ := Finset.mem_filter.mp hS
  obtain ⟨hSF,bad,_⟩ := Finset.mem_filter.mp del
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hSF,bad⟩,miss⟩

#print axioms actual_scaled_of_min
#print axioms actual_scaled
#print axioms actual_omitted
end
end JSP233.FrontierAvoiders
