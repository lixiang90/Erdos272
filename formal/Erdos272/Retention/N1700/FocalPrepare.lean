module

public import Erdos272.Retention.N1700.FocalRoot
public import Erdos272.Arithmetic.N1800.CosetError
public import Erdos272.Retention.N1700.FocalHigh

@[expose] public section
namespace JSP233.FocalPrepare
open StarCompletion APGeometry APCount41 APPrepare49 PreparedWitness48 PreparedClasses50
open LongTerminal35 RestrictedWitness44 PrivatePairExistence ActualPreparation208
open HarmonicAbel29 EndpointFinite208 NoHighTerminalResource208 LocalRecovery208
open PreparedWitness48 MiddleCoordinates51 DenseDeletion40 CovarianceFamily214 RootModel291012
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- A progression with lower endpoint c has at most N-c available steps.
The terminal codes for failure of the high witness see length L-c. -/
private theorem prepare {N c L : ℕ} {G : Finset (Finset ℤ)} {P : Finset ℤ} {s : ℝ}
    (hi : N<1800) {u : ℝ} (room : 2048*u≤((N-c+1:ℕ):ℝ)) (cap : u≤3/5)
    (hc : (c : ℤ)∈Ground N)
    (hG : Legal (Ground N) G) (hcL : c<L) (hLN : L≤N)
    (hroot : ∀ S∈G,¬IsAP S→(c : ℤ)∈S)
    (hP : P∈G) (hcP : (c : ℤ)∉P) (hLP : ∀ z∈P,(L : ℤ)≤z)
    {δ : ℝ} (hHigh : ((HighCut G (c:ℤ) (L:ℤ)).card:ℝ)≤(L:ℝ)*(Harmonic L-48/25)+11+δ)
    (hsmall : ((SmallAP G).card : ℝ)≤2*(N : ℝ)+s) :
    (G.card : ℝ)≤(PreparedCrooked G c L).card+(PreparedAP G c L).card+PreparationCost N L+s-
      (N:ℝ)*Harmonic N+(811/100)*N-(1119/100+u)*c+7+δ := by
  have hcN := (mem_ground N (c : ℤ)).mp hc
  have hc1 : 1≤c := by omega
  have hcLow : (c : ℤ)∈Ground (L-1) := by apply (mem_ground (L-1) (c : ℤ)).mpr;omega
  have hp := actual_preparation_count (L:=(L : ℤ)) hG hroot
  have hpR : (G.card : ℝ)≤(PreparedCrooked G c L).card+(PreparedAP G c L).card+N+
      (CrookedMembers G\HighMembers G c L).card+(LowCut G c).card+(HighCut G c L).card+(SmallAP G).card := by exact_mod_cast hp
  have hNo : ((CrookedMembers G\HighMembers G c L).card : ℝ)≤
      (L:ℝ)*Harmonic L+5*((L:ℝ)-c) := by
    have f := NoHighAPBound208.actual_failure_local_real hG hroot hP hcP hLP hcLow
    have t := actual_terminal_five (((L:ℤ)-c).toNat)
    have size : (((L:ℤ)-c).toNat:ℝ)=(L:ℝ)-c := by
      rw [show ((L:ℤ)-c).toNat=L-c by omega,Nat.cast_sub hcL.le]
    rw [size] at t
    unfold NoHigh208.Failure at f
    linarith only [f,t]
  have low : ((LowCut G (c:ℤ)).card:ℝ) ≤ EndpointAP208.EndpointCount (N-c) := by
    exact_mod_cast EndpointAP208.actual_low_cut_parameter_bound hG (show c≤N by omega)
  have estimate := endpoint_all48_25 (by omega : 2≤N-c+1) (by omega : N-c<N-c+1)
  have hH : Harmonic (N-c+1) ≤ 811/100 - ((c:ℝ)-1)/2048 := by
    have pre : Harmonic 2047≤823/100 :=
      (HarmonicSharp39.actual_harmonic_tight 2047 11 (by decide)).trans (by norm_num)
    have h := RootHeight20258.harmonic_tangent (N-c+1) 2048 (by decide)
    norm_num only [Nat.reduceSub,Nat.cast_ofNat] at h
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_sub (by omega : c≤N)] at h
    linarith only [h,pre,show (N:ℝ)≤1800 by exact_mod_cast hi.le]
  have hLow : ((LowCut G (c:ℤ)).card:ℝ) ≤ ((N-c+1:ℕ):ℝ)*(811/100-48/25)+11-u*c+u := by
    have mul := mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg (α:=ℝ) (N-c+1))
    have saving := mul_le_mul_of_nonneg_right room
      (sub_nonneg.mpr (show (1:ℝ)≤c by exact_mod_cast hc1))
    linarith only [mul,estimate,low,saving]
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_sub (by omega : c≤N)] at hLow
  dsimp only [PreparationCost]
  linarith only [hpR,hsmall,hNo,hLow,hHigh,cap]

/-- For a strict gap the high endpoint is forced to share a progression with c. -/
def adjust (L c : ℕ) : ℝ :=
  (L:ℝ)*(11/5+2*((L:ℝ)-c)/25)-(L:ℝ)*(Harmonic L-48/25)-11

theorem raw {N c L R : ℕ} {w : ℝ} (ok : PairedMiddle.Budget c L w) {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    {alpha beta fee s : ℝ} (g : Start N c L R F P T) (hN : 19≤N) (hi : N<1800)
    {u : ℝ} (room : 2048*u≤((N-c+1:ℕ):ℝ)) (cap : u≤3/5)
    {δ : ℝ} (mode : δ=0 ∨ (L<R ∧ δ=adjust L c))
    (hsmall : ((SmallAP (GenericRecovery291012.Readded N 12 F (c : ℤ))).card : ℝ)≤2*(N : ℝ)+s)
    (hex : ((EX (PreparedAP (GenericRecovery291012.Readded N 12 F (c : ℤ)) c L) R).card : ℝ)≤
      (129/200 : ℝ)*L*((N : ℝ)-R)+Width N L R*Harmonic N+N-
        alpha*N-beta*Width N L R+fee) :
    Recovery208.WidthProfile L (Width N L R)+(3/25)*L*((L:ℝ)-c)≤11*L+w*c+420+GeometryCost N L (Width N L R)+
      (N : ℝ)/4+(Omitted N c F).card-2*N+L-2*c+s-alpha*N-beta*Width N L R+fee-
      (N:ℝ)*Harmonic N+(811/100)*N-(1119/100+u)*c+7+δ := by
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
  have high : ((HighCut G (c:ℤ) (L:ℤ)).card:ℝ)≤(L:ℝ)*(Harmonic L-48/25)+11+δ := by
    rcases mode with zero|⟨lt,eq⟩
    · rw [zero,add_zero]
      have := (mem_ground N _).mp g.root_mem
      have := g.root_left
      have := g.left_right.trans g.right_ground
      exact actual_high_cut48_25 (c:=c) hG (by omega : 2≤L) (by omega)
    have bound := FocalHigh.high hG g.root_left (by
      intro S hs
      obtain ⟨mem,ap,_⟩ := actual_large_AP_member (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1
      have last : High S=L := (Finset.mem_filter.mp hs).2
      by_contra miss
      obtain ⟨v,hv,rv⟩ := (hout S mem miss).2
      have := (high_spec (isAP_nonempty ap)).2 v hv
      omega)
    rw [eq]
    unfold adjust
    linarith only [bound]
  have hp := prepare hi room cap
    g.root_mem hG g.root_left (g.left_right.trans g.right_ground) hroot
    (hsub g.right_member) g.right_avoids g.right_lower high hsmall
  have hj := PreparationBounds67702.actual_middle_custom x p hG g.root_left g.left_right g.right_ground
    (hsub g.right_member) g.right_lower hroot hout
    (fun S hS=>⟨(hx S hS).1,(hx S hS).2.2.1,(hx S hS).2.2.2.2.1,(hx S hS).2.2.2.2.2⟩)
  have hm := PairedMiddle.actual_prepared_middle_local ok x p (by have h:=g.root_left;omega : 1≤L)
    (by omega : N≤720896) g.root_left.le g.left_right g.right_ground hG hroot (hsub g.right_member) g.right_lower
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
end JSP233.FocalPrepare
