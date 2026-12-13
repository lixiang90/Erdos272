module

public import Erdos272.Retention.N1050.CrowdedRoot

@[expose] public section

namespace JSP233.CrowdedAvoiders
open StarCompletion APGeometry PrivatePairExistence DenseDeletion40 IntrinsicTriples208
open PureSource208 SourceBridge208 CoreUnionSource200000 MixedCore200000
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

open SieveConstants88404
set_option maxHeartbeats 1200000

private def intervals : ℕ → List ℕ → Bool
  | a, [] => decide (187≤a)
  | a, b::bs => decide (4≤a ∧ a≤549 ∧ 84*b≤UniformNumeric84364.value a+6160) &&
    intervals (b+1) bs

private theorem small_pool {N : ℕ} {S : Finset ℤ} (hi : N≤2^18) (sub : S⊆Ground N)
    (bad : ¬IsAP S) (small : S.card<187) {a : ℕ} (sz : a≤S.card)
    (bs : List ℕ) (ok : intervals a bs=true) : 84*S.card≤(Pool S).card+6160 := by
  induction bs generalizing a with
  | nil => simp only [intervals,decide_eq_true_eq] at ok; omega
  | cons b bs ih =>
    simp only [intervals,Bool.and_eq_true,decide_eq_true_eq] at ok
    by_cases low : S.card≤b
    · have lim := UniformCardPool20258.pool_floor hi sub bad ok.1.1 ok.1.2.1 sz le_rfl
      omega
    exact ih (by omega) ok.2

/-- A supporting line near the critical size avoids requiring a
uniform quadratic improvement all the way to the largest sizes. -/
private theorem price {N : ℕ} {S : Finset ℤ} (hi : N≤2^11) (sub : S⊆Ground N)
    (bad : ¬IsAP S) (sz : 89≤S.card) : 84*(S.card:ℝ)-6160≤(Pool S).card := by
  by_cases small : S.card<187
  · have lim := small_pool (by omega) sub bad small sz
      [101,109,116,121,126,130,134,138,142,146,150,154,159,164,170,177,186] (by decide +kernel)
    rw [sub_le_iff_le_add]
    exact_mod_cast lim
  have big : (187:ℝ)≤S.card := by exact_mod_cast le_of_not_gt small
  linarith only [JointAvoiders.pool_margin hi sub bad (by omega),big,sq_nonneg ((S.card:ℝ)-187)]

/-- In a near-extremal family the minimum size of a crooked avoider controls
both the rooted count and the price paid by every avoider. -/
theorem actual_scaled_of_min {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ}
    (lo : 1050 ≤ N) (hi : N < 1095) (hc : c ∈ Ground N)
    (hF : Legal (Ground N) F) (near : B N ≤ F.card)
    (large : ∀ S ∈ CrookedMembers F, c ∉ S → 89 ≤ S.card) :
    100*((CrookedMembers F).filter (fun S => c ∉ S)).card ≤ 793*N := by
  let H := CrookedMembers F
  let E := H.filter (fun S => c ∉ S)
  change 100*E.card ≤ 793*N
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
  have nlo : (1050 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast lo
  have nhi : n ≤ 1094 := by dsimp only [n]; exact_mod_cast (show N ≤ 1094 by omega)
  have sl : (89 : ℝ) ≤ s := by
    dsimp only [s]
    exact_mod_cast large T (Finset.mem_filter.mp hT).1 miss
  have er : (793/100)*n ≤ (E.card : ℝ) := by
    have a : 793*n ≤ 100*(E.card:ℝ) := by dsimp only [n]; exact_mod_cast (show 793*N ≤ 100*E.card by omega)
    linarith only [a]
  have mass : (E.card : ℝ)*(84*s-6160) ≤ ∑ S ∈ F, ((Pool S).card : ℝ) := calc
    _ = ∑ _S ∈ E, (84*s-6160) := by simp [mul_sub]
    _ ≤ ∑ S ∈ E, ((Pool S).card : ℝ) := by
      apply Finset.sum_le_sum
      intro S hS
      have hs : s ≤ (S.card : ℝ) := by dsimp only [s]; exact_mod_cast minimal S hS
      have big := large S (Finset.mem_filter.mp hS).1 (Finset.mem_filter.mp hS).2
      have cost := price (by omega : N≤2^11) (hF.1 S (esub hS))
        (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2 big
      linarith only [cost,hs]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg esub (fun _ _ _ => by positivity)
  have quad := MixedOmitter20258.actual_quadratic (by omega : 2 ≤ N) hF (esub hT) miss sz
  change ((RootPart H c).card : ℝ) ≤ s*n-(s^2+3*s)/2 at quad
  have coeff : 0 ≤ 15*(84*s-6160)/11-n := by linarith only [nhi,sl]
  have product := mul_nonneg (sub_nonneg.mpr er) coeff
  have np : 0 < n := by linarith only [nlo]
  have pay : (E.card : ℝ)-(793/100)*n+(793/100)*(15*(84*s-6160)/11) ≤
      6*(∑ S ∈ F, ((Pool S).card : ℝ))/((22/5)*n) := by
    apply (le_div_iff₀ (by positivity : 0 < (22/5)*n)).mpr
    nlinarith only [mass,product]
  let g := 1/((22/5)*n)
  have bound := JointShadow.actual (by omega : 1000 ≤ N) (by omega) (by norm_num : (3:ℝ)≤22/5) hF
  have joint : ((F.filter IsAP).card : ℝ)+6*(∑ S∈F,((Pool S).card:ℝ))/((22/5)*n) ≤
      (129/800+253861/1000000)*n^2+(777/100)*n := by
    rw [show 6*(∑ S∈F,((Pool S).card:ℝ))/((22/5)*n)=6*g*(∑ S∈F,((Pool S).card:ℝ)) by unfold g; ring]
    rw [alpha_one] at bound
    dsimp only [g,n] at *
    linarith only [bound,sq_nonneg (N:ℝ),np]
  have part : (RootPart H c).card+E.card=H.card := Finset.card_filter_add_card_filter_not _
  have total : (F.filter IsAP).card+H.card=F.card := Finset.card_filter_add_card_filter_not _
  have partR : ((RootPart H c).card : ℝ)+E.card=H.card := by exact_mod_cast part
  have totalR : ((F.filter IsAP).card : ℝ)+H.card=F.card := by exact_mod_cast total
  have lower := RawEndpoint113.original_quarter_card_lower (by omega : 1≤N) near
  change n^2/2-n/4 ≤ (F.card : ℝ) at lower
  have span := mul_nonneg (sub_nonneg.mpr nlo) (sub_nonneg.mpr nhi)
  linarith only [pay,joint,quad,partR,totalR,lower,span,nlo,nhi,
    sq_nonneg (s-n+3/2+(793/100)*15*84/11)]

theorem actual_scaled {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ}
    (lo : 1050 ≤ N) (hi : N < 1095) (hc : c ∈ Ground N)
    (hF : Legal (Ground N) F) (near : B N ≤ F.card)
    (root : ∀ S ∈ Retained N 12 F, ¬IsAP S → c ∈ S) :
    100*((CrookedMembers F).filter (fun S => c ∉ S)).card ≤ 793*N := by
  apply actual_scaled_of_min lo hi hc hF near
  intro S hS miss
  obtain ⟨hSF,bad⟩ := Finset.mem_filter.mp hS
  have := CrowdedRoot.actual_omitter_size lo (by omega) hF near root hSF miss
  omega

theorem actual_omitted {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ}
    (lo : 1050 ≤ N) (hi : N < 1095) (hc : c ∈ Ground N)
    (hF : Legal (Ground N) F) (near : B N ≤ F.card)
    (root : ∀ S ∈ Retained N 12 F, ¬IsAP S → c ∈ S) :
    100*(TerminalDeficit51.OmittedAvoiders N 12 F c).card ≤ 793*N := by
  apply (Nat.mul_le_mul_left 100 (Finset.card_le_card ?_)).trans (actual_scaled lo hi hc hF near root)
  intro S hS
  obtain ⟨del,miss⟩ := Finset.mem_filter.mp hS
  obtain ⟨hSF,bad,_⟩ := Finset.mem_filter.mp del
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hSF,bad⟩,miss⟩

theorem fewer {N t : ℕ} {v : ℝ} (tn : 335≤t) (ok : 0≤v ∧ (1000000000:ℝ)≤1716*v*t^2)  {F A : Finset (Finset ℤ)} (lo : 1050≤N) (hi : N<2^11)
    (legal : Legal (Ground N) F) (sub : A⊆F) (bad : ∀ S∈A, ¬IsAP S)
    (large : ∀ S∈A, t*N<1000*S.card) : (A.card:ℝ)≤v*N := by
  have law : Legal (Ground N) A := ⟨fun S hs => legal.1 S (sub hs),
    fun S hs T ht => legal.2 S (sub hs) T (sub ht)⟩
  have cap := IntrinsicTriples208.actual_capacity law
  rw [ground_card] at cap
  have bound : (∑ S∈A,((IntrinsicTriples208.Pool S).card:ℝ))≤N.choose 3 := by exact_mod_cast cap
  have mass : (A.card:ℝ)*((N:ℝ)^2*(286*(t:ℝ)^2/1000000000))≤(N.choose 3:ℝ) := by
    rw [show (A.card:ℝ)*((N:ℝ)^2*(286*(t:ℝ)^2/1000000000))=∑ _S∈A,(N:ℝ)^2*(286*(t:ℝ)^2/1000000000) by simp]
    apply le_trans _ bound
    apply Finset.sum_le_sum
    intro S hs
    have big := (large S hs).le
    have largeN := Nat.mul_le_mul tn lo
    have nr : (t:ℝ)*N≤1000*S.card := by exact_mod_cast big
    have sq := pow_le_pow_left₀ (by positivity : (0:ℝ)≤(t:ℝ)*N) nr 2
    have ht : (352:ℝ)≤S.card := by exact_mod_cast (show 352≤S.card by omega)
    have h := JointAvoiders.pool_margin (by omega : N≤2^11) (legal.1 S (sub hs)) (bad S hs) (by omega)
    nlinarith only [sq,h,mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) S.card)]
  have pos : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  rw [APResidual208.cast_choose_three] at mass
  have cube := mul_le_mul_of_nonneg_right pos (sq_nonneg (N:ℝ))
  have tv : 0<(t:ℝ) := by exact_mod_cast (show 0<t by omega)
  have vp := ok.1
  apply le_of_mul_le_mul_right _ (show 0<(N:ℝ)^2*(286*(t:ℝ)^2/1000000000) by positivity)
  change (A.card:ℝ)*_≤_
  nlinarith only [mass,cube,pos,mul_le_mul_of_nonneg_right ok.2 (show 0≤(N:ℝ)^3 by positivity)]

#print axioms fewer
#print axioms actual_scaled_of_min
#print axioms actual_scaled
#print axioms actual_omitted
end
end JSP233.CrowdedAvoiders
