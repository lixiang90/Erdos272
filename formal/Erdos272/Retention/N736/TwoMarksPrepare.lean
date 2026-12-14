module

public import Erdos272.Counting.N800.TransferLeft

public import Erdos272.Retention.N850.ChainBoundary
public import Erdos272.Retention.N1000.VisiblePrepare

@[expose] public section
namespace JSP233.TwoMarksPrepare
open StarCompletion APGeometry APCount41 APPrepare49 PreparedWitness48 PreparedClasses50
open LongTerminal35 RestrictedWitness44 PrivatePairExistence ActualPreparation208
open HarmonicAbel29 EndpointFinite208 NoHighTerminalResource208 LocalRecovery208
open PreparedWitness48 MiddleCoordinates51 DenseDeletion40 CovarianceFamily214 RootModel291012
open scoped Classical
noncomputable section
set_option autoImplicit false

open PairedMiddle
set_option maxHeartbeats 1400000

private theorem middle {N c L R : ℕ} (ok : L≤790) {G : Finset (Finset ℤ)}
    {P : Finset ℤ} (x p : Finset ℤ → ℤ)
    (lo : 18≤N) (hhigh : N≤1263) (hcL : c≤L) (hLR : L≤R) (hRN : R≤N)
    (hG : Legal (Ground N) G) (hroot : ∀S∈G,¬IsAP S→(c : ℤ)∈S)
    (hP : P∈G) (hLP : ∀z∈P,(L : ℤ)≤z)
    (hW : ∀S∈PreparedCrooked G c L,
      IntrinsicPair c S {x S,p S} ∧ x S<p S ∧ (L : ℤ)<p S) :
    ((CM (PreparedCrooked G c L) p R).card : ℝ)+(EM (PreparedAP G c L) c R).card+
      ((R : ℝ)+(129/200)*L)*(N-R)+(164/1000)*L*((L:ℝ)-c)+c*((L:ℝ)-c)/12 ≤
      (N : ℝ)^2/2-RawEndpoint115.ProfileDeficit L (N-R)+315*L/100-(115/100)*c-CrowdedMoment.credit c*c+39-((R:ℝ)-c)/2 := by
  obtain ⟨e,he,hcount⟩ := MiddleJoint51.actual_prepared_middle_resource_sum x p hG hcL hLR hRN
    hroot hP hLP hW
  have hc : ((CM (PreparedCrooked G c L) p R).card : ℝ)+(EM (PreparedAP G c L) c R).card ≤
      ((∑d∈Finset.Icc 1 N,
        MiddleJoint51.ResourceCount (c/d) ((L-c)/d) ((R-c)/d) (e d) : ℕ) : ℝ) := by
    exact_mod_cast hcount
  have hm := VisibleTriangle.resource (hcL.trans ok) hcL hLR hRN hhigh lo e he
  unfold CovarianceScalar213.K at hm
  unfold RawEndpoint115.ProfileDeficit
  linarith only [hm,hc]

/-- Two tangents pay for the missing right-end positions. -/
def Savings (k : ℕ) (u : ℝ) :=
  u=0 ∨ (280≤k ∧ u=54/100) ∨ (342≤k ∧ u=66/100)

private theorem saved {k : ℕ} {u : ℝ} (hi : k≤749) (room : Savings k u) :
    (k:ℝ)*Harmonic k ≤ k*(720/100)-u*(749-k) := by
  have kr : (k:ℝ)≤749 := by exact_mod_cast hi
  have kp := Nat.cast_nonneg (α:=ℝ) k
  have top := Dual1310Harmonic.bound 749 7197 hi (by decide +kernel)
  rcases room with zero|h
  · rw [zero]
    linarith only [mul_le_mul_of_nonneg_left top kp,kp]
  by_cases l : k≤495
  · have kt : (k:ℝ)≤495 := by exact_mod_cast l
    have pre := Dual1310Harmonic.bound 349 6434 (le_refl 349) (by decide +kernel)
    have tan := RootHeight20258.harmonic_tangent k 350 (by decide)
    norm_num only [Nat.reduceSub,Nat.cast_ofNat] at tan
    have a := mul_le_mul_of_nonneg_left tan kp
    have b := mul_le_mul_of_nonneg_left pre kp
    rcases h with ⟨low,rfl⟩|⟨low,rfl⟩
    · have m : (280:ℝ)≤k := by exact_mod_cast low
      linarith only [a,b,m,kt,mul_nonneg (sub_nonneg.mpr m) (sub_nonneg.mpr kt)]
    · have m : (342:ℝ)≤k := by exact_mod_cast low
      linarith only [a,b,m,kt,mul_nonneg (sub_nonneg.mpr m) (sub_nonneg.mpr kt)]
  have pre := Dual1310Harmonic.bound 749 7197 (le_refl 749) (by decide +kernel)
  have tan := RootHeight20258.harmonic_tangent k 750 (by decide)
  norm_num only [Nat.reduceSub,Nat.cast_ofNat] at tan
  have m : (495:ℝ)≤k := by exact_mod_cast (show 495≤k by omega)
  have small : u≤66/100 := by rcases h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num
  linarith only [mul_le_mul_of_nonneg_left tan kp,mul_le_mul_of_nonneg_left pre kp,
    mul_le_mul_of_nonneg_right small (sub_nonneg.mpr kr),kr,m,
    mul_nonneg (sub_nonneg.mpr m) (sub_nonneg.mpr kr)]

private theorem prepare {N c L : ℕ} {G : Finset (Finset ℤ)} {P : Finset ℤ} {s : ℝ}
    (hi : N<750) (cut : L≤680) {u : ℝ} (room : Savings (N-c+1) u) (cap : u≤1)
    (hc : (c : ℤ)∈Ground N)
    (hG : Legal (Ground N) G) (hcL : c<L) (hLN : L≤N)
    (hroot : ∀ S∈G,¬IsAP S→(c : ℤ)∈S)
    (hP : P∈G) (hcP : (c : ℤ)∉P) (hLP : ∀ z∈P,(L : ℤ)≤z)
    {δ : ℝ} (hpR : (G.card : ℝ)≤(PreparedCrooked G c L).card+(PreparedAP G c L).card+N+
      (CrookedMembers G\HighMembers G c L).card+EndpointAP208.EndpointCount (N-c)+
      ((L:ℝ)*(Harmonic L-48/25)+11+δ)+(SmallAP G).card)
    (hsmall : ((SmallAP G).card : ℝ)≤2*(N : ℝ)+s) :
    (G.card : ℝ)≤(PreparedCrooked G c L).card+(PreparedAP G c L).card+PreparationCost N L+s-
      (N:ℝ)*Harmonic N+(720/100)*N-(1028/100+u)*c+30-(L:ℝ)*Harmonic L+(320/100)*c+δ := by
  have hcN := (mem_ground N (c : ℤ)).mp hc
  have hc1 : 1≤c := by omega
  have hNo := TransferLeft.bound hG hroot hP hcP hLP hcL cut
  unfold NoHigh208.Failure at hNo
  have estimate := endpoint_all48_25 (by omega : 2≤N-c+1) (by omega : N-c<N-c+1)
  have hLow : (EndpointAP208.EndpointCount (N-c):ℝ) ≤ ((N-c+1:ℕ):ℝ)*(720/100-48/25)+11-u*c+u := by
    have gain := saved (by omega : N-c+1≤749) room
    have nonneg : 0≤u := by rcases room with h|⟨_,h⟩|⟨_,h⟩ <;> rw [h] <;> norm_num
    have len : (c:ℝ)-1≤749-((N-c+1:ℕ):ℝ) := by
      rw [Nat.cast_add,Nat.cast_one,Nat.cast_sub (by omega : c≤N)]
      linarith only [show (N:ℝ)≤749 by exact_mod_cast (show N≤749 by omega)]
    linarith only [estimate,gain,mul_le_mul_of_nonneg_left len nonneg]
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_sub (by omega : c≤N)] at hLow
  dsimp only [PreparationCost]
  linarith only [hpR,hsmall,hNo,hLow,cap]

/-- Use the left-witness count for all three endpoint estimates. -/
def adjust (N L c : ℕ) (a : ℝ) : ℝ :=
  (c:ℝ)*a-(L:ℝ)*(Harmonic L-48/25)-11-N+2

theorem raw {N c L R : ℕ} (ok : L≤680) {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    {alpha beta fee s : ℝ} (g : Start N c L R F P T) (hN : 19≤N) (hi : N<750)
    {u : ℝ} (room : Savings (N-c+1) u) (cap : u≤1)
    {δ p0 i : ℝ}
    (mode : δ=0 ∨ (L<R ∧ (adjust N L c (3/2+((L:ℝ)-c)/12)≤δ ∨
      (350≤N-c ∧ δ=adjust N L c (3/2+((L:ℝ)-c)/12)-ChainEnd.eraseCost p0 i N L c))))
    (even : p0=0 ∨ ¬ExclusiveExterior.EvenRoot F c)
    (third : i=0 ∨ ¬ReachHead.TripleRoot F c)
    (hsmall : ((SmallAP (GenericRecovery291012.Readded N 12 F (c : ℤ))).card : ℝ)≤2*(N : ℝ)+s)
    (hex : ((EX (PreparedAP (GenericRecovery291012.Readded N 12 F (c : ℤ)) c L) R).card : ℝ)≤
      (129/200 : ℝ)*L*((N : ℝ)-R)+Width N L R*Harmonic N+N-
        alpha*N-beta*Width N L R+fee) :
    Recovery208.WidthProfile L (Width N L R)+(164/1000)*L*((L:ℝ)-c)+c*((L:ℝ)-c)/12≤315*L/100-(115/100)*c-CrowdedMoment.credit c*c+39-((R:ℝ)-c)/2+GeometryCost N L (Width N L R)+
      (N : ℝ)/4+(Omitted N c F).card-2*N+L-2*c+s-alpha*N-beta*Width N L R+fee-
      (N:ℝ)*Harmonic N+(720/100)*N-(1028/100+u)*c+30-(L:ℝ)*Harmonic L+(320/100)*c+δ := by
  let G := GenericRecovery291012.Readded N 12 F (c : ℤ)
  have hGF : G⊆F := Finset.sdiff_subset
  have hG : Legal (Ground N) G :=
    ⟨fun S hS=>g.legal.1 S (hGF hS),fun S hS U hU hne=>g.legal.2 S (hGF hS) U (hGF hU) hne⟩
  have hsub := GenericRecovery291012.actual_retained_subset_readded N 12 F (c : ℤ)
  have hroot : ∀S∈G,¬IsAP S→(c : ℤ)∈S := GenericRecovery291012.actual_readded_root g.root
  have ha := TerminalDeficit51.actual_avoider_readdition N 12 F (c : ℤ)
  have hout : ∀S∈G,(c : ℤ)∉S→(∃u∈S,u≤(L : ℤ))∧∃v∈S,(R : ℤ)≤v := by
    intro S hS hcS
    have hv : S∈Avoiders G (c : ℤ) := Finset.mem_filter.mpr ⟨hS,hcS⟩
    change Avoiders G (c : ℤ)=_ at ha
    rw [ha] at hv
    exact g.outside S (Finset.mem_filter.mp hv).1 hcS
  obtain ⟨x,p,hx⟩ := actual_prepared_witness_choices hG hroot
    (by exact_mod_cast g.root_left.le : (c : ℤ)≤L)
    (by exact_mod_cast g.left_right : (L : ℤ)≤R) (hsub g.left_member) g.left_avoids g.left_upper
  have le := g.root_left.le.trans (g.left_right.trans g.right_ground)
  have hpR : (G.card : ℝ)≤(PreparedCrooked G c L).card+(PreparedAP G c L).card+N+
      (CrookedMembers G\HighMembers G c L).card+EndpointAP208.EndpointCount (N-c)+
      ((L:ℝ)*(Harmonic L-48/25)+11+δ)+(SmallAP G).card := by
    rcases mode with zero|⟨lt,eq⟩
    · have := (mem_ground N _).mp g.root_mem
      have := g.root_left
      have := g.left_right.trans g.right_ground
      have high := actual_high_cut48_25 (c:=c) hG (by omega : 2≤L) (by omega)
      have low : ((LowCut G (c:ℤ)).card:ℝ) ≤ EndpointAP208.EndpointCount (N-c) := by
        exact_mod_cast EndpointAP208.actual_low_cut_parameter_bound hG le
      have hp := actual_preparation_count (L:=(L : ℤ)) hG hroot
      have orig : (G.card : ℝ)≤(PreparedCrooked G c L).card+(PreparedAP G c L).card+N+
          (CrookedMembers G\HighMembers G c L).card+(LowCut G c).card+(HighCut G c L).card+(SmallAP G).card := by exact_mod_cast hp
      linarith only [orig,high,low,zero]
    have hit : ∀ S∈HighCut G (c:ℤ) (L:ℤ),(c:ℤ)∈S := by
      intro S hs
      obtain ⟨mem,ap,_⟩ := actual_large_AP_member (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1
      have last : High S=L := (Finset.mem_filter.mp hs).2
      by_contra miss
      obtain ⟨v,hv,rv⟩ := (hout S mem miss).2
      have := (high_spec (isAP_nonempty ap)).2 v hv
      omega
    rcases eq with e|⟨span,e⟩
    · have b := FusionBoundary.charge (a:=3/2+((L:ℝ)-c)/12) hG g.root_left le (by omega)
        hroot (hsub g.right_member) g.right_lower hit (.inr rfl)
      unfold adjust at e; linarith only [b,e]
    have a : p0=0 ∨ ¬ExclusiveExterior.EvenRoot G c := even.imp_right fun no ⟨S,hs,r⟩ => no ⟨S,hGF hs,r⟩
    have b : i=0 ∨ ¬ReachHead.TripleRoot G c := third.imp_right fun no ⟨S,hs,r⟩ => no ⟨S,hGF hs,r⟩
    have h := ChainBoundary.charge hG g.root_left (g.left_right.trans g.right_ground) (by omega)
      span a b hroot (hsub g.right_member) g.right_lower hit (.inr rfl)
    rw [e]
    unfold adjust
    linarith only [h]
  have hp := prepare hi ok room cap
    g.root_mem hG g.root_left (g.left_right.trans g.right_ground) hroot
    (hsub g.right_member) g.right_avoids g.right_lower hpR hsmall
  have hj := PreparationBounds67702.actual_middle_custom x p hG g.root_left g.left_right g.right_ground
    (hsub g.right_member) g.right_lower hroot hout
    (fun S hS=>⟨(hx S hS).1,(hx S hS).2.2.1,(hx S hS).2.2.2.2.1,(hx S hS).2.2.2.2.2⟩)
  have hm := middle (by omega) x p (by omega : 18≤N)
    (by omega : N≤1263) g.root_left.le g.left_right g.right_ground hG hroot (hsub g.right_member) g.right_lower
    (fun S hS=>⟨(hx S hS).1,(hx S hS).2.1,(hx S hS).2.2.2.1⟩)
  have hcard : (G.card : ℝ)+(Omitted N c F).card=F.card := by
    exact_mod_cast GenericRecovery291012.actual_card_identity N 12 F (c : ℤ)
  have hb := RawEndpoint113.original_quarter_card_lower (by omega : 1≤N) g.near_card
  dsimp only [Width] at hex ⊢
  rw [RawRecovery208.width_profile_eq]
  dsimp only [PreparationCost] at hp
  dsimp only [GeometryCost]
  linarith only [hp,hj,hm,hex,hcard,hb]

#print axioms raw
end
end JSP233.TwoMarksPrepare
