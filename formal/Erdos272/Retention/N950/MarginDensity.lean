module

public import Erdos272.Retention.N950.MarginProfile
public import Erdos272.Retention.N950.MarginSeven
public import Erdos272.Retention.N1050.CrowdedFee
public import Erdos272.Counting.N950.MarginObstruction
public import Erdos272.Retention.N10000.SpacingDensity

@[expose] public section
namespace JSP233.MarginDensity
open StarCompletion APGeometry APCount41 APPrepare49 DenseDeletion40 PrivatePairExistence
open scoped Classical
noncomputable section
set_option autoImplicit false

private theorem price_mono {n s u : ℝ} (su : s ≤ u) (up : s+u+3 ≤ 2*n) :
    s*n-(s^2+3*s)/2 ≤ u*n-(u^2+3*u)/2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr su) (sub_nonneg.mpr up)]

open RootModel291012 MarginSquare

/-- Separate the cases with and without a progression of even step through the root. -/
def Stage (m : ℕ) (y z e h : ℝ) : Prop :=
  (2≤m ∧ ∃ p, JointEven.Saving m p ∧ ∃ x w v u, Pair y z p e h x w v u) ∨
    (y=0 ∧ ∃ w v, Intervals z e h w v)

set_option maxHeartbeats 1400000 in
theorem raise {N c L R m t : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ} {y z e h : ℝ}
    (lo : 950≤N) (hi : N<1000) (g : Start N c L R F P T)
    (lt : L<R) (small : L≤790) (fitL : 1000*L<495*N) (wide : 110≤R-c-1)
    (spec : FocalExterior.Spec m z) (steps : ∀ S∈F, IsAP S → (c:ℤ)∉S → Step S≤m)
    (less : ((Omitted N c F).card:ℝ)+FocalExterior.extra m (Width N L R)≤e*N)
    (short : MarginSeven.Cut F c m y) (fit : Stage m y z e h) (u : t≤607)
    (budget : h < 950*((1/2-1/242)-(t:ℝ)/1000+((t:ℝ)/1000)^2/2)+3*t/2000) :
    ∀ S∈F,(c:ℤ)∉S → t*N<1000*S.card := by
  have nlo : (950:ℝ)≤N := by exact_mod_cast lo
  let q : ℝ := (Avoiders (F.filter IsAP) (c:ℤ)).card-FocalExterior.extra m (Width N L R)
  have raw {p : ℝ} (gap : p=0 ∨ (JointEven.Saving m p ∧ ¬ExclusiveExterior.EvenRoot F c)) :=
    (MarginProfile.early lo (by omega) g gap spec steps (by omega) (VisibleProfile.harmonic (by omega))).2.2.2 lt small (by omega) wide
  have cl : (c:ℝ)≤L := by exact_mod_cast g.root_left.le
  have fee : q+0*c*((N:ℝ)-R)/4≤(1+z-y)*L*((N:ℝ)-R)-c*((N:ℝ)-R)+CrowdedFee.left z*L+CrowdedFee.right z*((N:ℝ)-R)-c+2 := by
    have f := MarginSeven.actual_progressions m z spec g short (Nat.zero_le L) (.inl rfl) (by
      intro S hs ap _ _ _
      exact le_trans (by norm_num : ((0:ℕ):ℤ)≤1)
        ((mem_ground N _).mp (g.legal.1 S hs (low_spec (isAP_nonempty ap)).1)).1) steps
    simpa only [q,Width,Nat.cast_zero,zero_mul] using f
  intro S hs miss
  by_contra! bad
  have sub : CommonKernel (Ground N) F (c:ℤ) ⊆ S := fun _ hx =>
    (Finset.mem_filter.mp hx).2 S (Finset.mem_filter.mpr ⟨hs,miss⟩)
  have ker : 1000*(CommonKernel (Ground N) F (c:ℤ)).card ≤ 607*N := by
    have := Finset.card_le_card sub
    have := Nat.mul_le_mul_right N u
    omega
  have obs := MarginObstruction.actual lo (by omega) (by have := g.root_left; omega) ker g.root_mem g.legal g.near_card g.root
  have zero : (0:ℝ)*L ≤ c := by simp
  have full : (c:ℝ) ≤ 1*L := by simpa only [one_mul] using cl
  have bound : (1/2-1/242)*(N : ℝ)^2 ≤ ((RootPart (CrookedMembers F) (c : ℤ)).card : ℝ)+h*N := by
    have extra : 0≤FocalExterior.extra m (Width N L R) := by
      unfold FocalExterior.extra Width
      have rn := (show (R:ℝ)≤N by exact_mod_cast g.right_ground)
      split_ifs <;> linarith only [rn,Nat.cast_nonneg (α:=ℝ) L]
    rcases fit with ⟨m2,p,save,x,w,v,u,a,b,d⟩|⟨rfl,w,v,a,b⟩
    · by_cases even : ExclusiveExterior.EvenRoot F c
      · have fee' := MarginSeven.actual_progressions m z spec g short g.root_left.le (.inr m2) (by
          intro S hs ap miss d right
          have cr : (c:ℤ)≤R := by exact_mod_cast g.root_left.le.trans g.left_right
          exact ExclusiveExterior.aligned g.legal even hs ap d miss (cr.trans right)) steps
        have pay : q+1*c*((N:ℝ)-R)/4≤(1+z-y)*L*((N:ℝ)-R)-c*((N:ℝ)-R)+
            CrowdedFee.left z*L+CrowdedFee.right z*((N:ℝ)-R)-c+2 := by simpa only [q,Width,one_mul] using fee'
        rcases le_total (c:ℝ) (x*L) with low|high
        · have cap := charge nlo zero low (raw (.inl rfl)) less pay (by norm_num) (by norm_num) a
          dsimp only [q] at cap
          linarith only [obs.2.1,cap,less,extra]
        · have cap := charge nlo high full (raw (.inl rfl)) less pay (by norm_num) (by norm_num) b
          dsimp only [q] at cap
          linarith only [obs.1,cap,less,extra]
      · have cap := charge nlo zero full (raw (.inr ⟨save,even⟩)) less fee (by norm_num) (by norm_num) d
        dsimp only [q] at cap
        linarith only [obs.2.2.1 even,cap,less,extra]
    · rcases le_total (c:ℝ) (39/50*L) with low|high
      · have cap := charge nlo zero low (raw (.inl rfl)) less fee (by norm_num) (by norm_num) a
        dsimp only [q] at cap
        linarith only [obs.2.1,cap,less,extra]
      · have cap := charge nlo high full (raw (.inl rfl)) less fee (by norm_num) (by norm_num) b
        dsimp only [q] at cap
        linarith only [obs.2.2.2,cap,less,extra]
  have tn : (t:ℝ)≤607 := by exact_mod_cast u
  have tpos := Nat.cast_nonneg (α:=ℝ) t
  have nn := Nat.cast_nonneg (α:=ℝ) N
  let A := (1/2-1/242)-(t:ℝ)/1000+((t:ℝ)/1000)^2/2
  have pos : 0≤A := by dsimp [A]; linarith only [tn,sq_nonneg ((t:ℝ)/1000-607/1000)]
  have pay := mul_le_mul_of_nonneg_right nlo (mul_nonneg pos nn)
  have rate := mul_lt_mul_of_pos_right budget (show (0:ℝ)<N by linarith only [nlo])
  dsimp only [A] at pay
  have proper : S ⊂ Ground N := Finset.ssubset_iff_subset_ne.mpr
    ⟨g.legal.1 S hs,fun he => miss (he ▸ g.root_mem)⟩
  have smaller : S.card<N := by simpa only [ground_card] using Finset.card_lt_card proper
  have quad := MixedOmitter20258.actual_quadratic (by omega : 2 ≤ N) g.legal hs miss (by omega)
  unfold ShortTransversal20258.rootPrice at quad
  have low : 1000*(S.card:ℝ)≤t*N := by exact_mod_cast bad
  have mono := price_mono (s:=(S.card:ℝ)) (u:=(t:ℝ)*N/1000) (n:=(N:ℝ))
    (by linarith only [low]) (by linarith only [low,nlo,mul_le_mul_of_nonneg_right tn nn])
  linarith only [bound,pay,rate,quad,mono,nlo,mul_nonneg tpos nn]

#print axioms raise
end
end JSP233.MarginDensity
