module

public import Erdos272.Retention.N1600.SpikeProfile
public import Erdos272.Retention.N1700.FocalFee
public import Erdos272.Counting.N1600.SpikeObstruction
public import Erdos272.Retention.N10000.SpacingDensity

@[expose] public section
namespace JSP233.SpikeDensity
open StarCompletion APGeometry APCount41 APPrepare49 DenseDeletion40 PrivatePairExistence
open scoped Classical
noncomputable section
set_option autoImplicit false

private theorem price_mono {n s u : ℝ} (su : s ≤ u) (up : s+u+3 ≤ 2*n) :
    s*n-(s^2+3*s)/2 ≤ u*n-(u^2+3*u)/2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr su) (sub_nonneg.mpr up)]

open RootModel291012 SpikeSquare

/-- The first increase in density needs the larger multiplier on demand. -/
def Test (m : ℕ) (z e h f g j : ℝ) : Prop :=
  (∃ w, Fits z 0 0 e w h f g j) ∨
    (2≤m ∧ ∃ p w, ExclusiveExterior.Saving m p ∧ Pair z p e w h f g j)

def Stage (m : ℕ) (z e h : ℝ) : Prop :=
  Test m z e (h-37/2-5*e) 5 110 (61/250) ∨ Test m z e (h-37/2-4*e) 4 93 (327/500)

set_option maxHeartbeats 1400000 in
theorem raise {N c L R m t : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ} {z e h : ℝ}
    (lo : 1600≤N) (hi : N<1700) (g : Start N c L R F P T)
    (lt : L<R) (small : L≤867)
    (spec : FocalExterior.Spec m z) (steps : ∀ S∈F, IsAP S → (c:ℤ)∉S → Step S≤m)
    (less : ((Omitted N c F).card:ℝ)+FocalExterior.extra m (Width N L R)≤e*N)
    (fit : Stage m z e h) (u : t≤900) (hp : 0≤h)
    (budget : h < 1600*((1/2-1/242)-(t:ℝ)/1000+((t:ℝ)/1000)^2/2)) :
    ∀ S∈F,(c:ℤ)∉S → t*N<1000*S.card := by
  have nlo : (1600:ℝ)≤N := by exact_mod_cast lo
  let q : ℝ := (Avoiders (F.filter IsAP) (c:ℤ)).card
  have raw {p : ℝ} (gap : p=0 ∨ (ExclusiveExterior.Saving m p ∧ ¬ExclusiveExterior.EvenRoot F c)) :=
    (SpikeProfile.early lo (by omega) g gap spec steps (by omega) (SpikeProfile.harmonic (by omega))).2 lt small
  have cl : (c:ℝ)≤L := by exact_mod_cast g.root_left.le
  have fee : q+0*c*((N:ℝ)-R)/4≤(1+z)*L*((N:ℝ)-R)-c*((N:ℝ)-R)+ExclusiveSquare.rate z*((L:ℝ)+(N-R))+11 := by
    have f := FocalFee.actual_progressions m z spec g (Nat.zero_le L) (.inl rfl) (by
      intro S hs ap _ _ _
      exact le_trans (by norm_num : ((0:ℕ):ℤ)≤1)
        ((mem_ground N _).mp (g.legal.1 S hs (low_spec (isAP_nonempty ap)).1)).1) steps
    simpa only [q,Nat.cast_zero,zero_mul] using f
  have obs := SpikeObstruction.actual lo (by omega) g.root_mem g.legal g.near_card g.root
  have pay {h f u j : ℝ} (fp : 0≤f) (jp : 0≤j) (test : Test m z e h f u j) :
      f*q+u*c+j*(c:ℝ)^2≤h*N := by
    rcases test with ⟨w,s⟩|⟨m2,p,w,save,s,b⟩
    · exact charge nlo (Nat.cast_nonneg c) cl (raw (.inl rfl)) less fee fp jp s
    by_cases even : ExclusiveExterior.EvenRoot F c
    · have fee' := FocalFee.actual_progressions m z spec g g.root_left.le (.inr m2) (by
        intro S hs ap miss d right
        have cr : (c:ℤ)≤R := by exact_mod_cast g.root_left.le.trans g.left_right
        exact ExclusiveExterior.aligned g.legal even hs ap d miss (cr.trans right)) steps
      apply charge nlo (Nat.cast_nonneg c) cl (raw (.inl rfl)) less _ fp jp s
      simpa only [q,one_mul] using fee'
    · exact charge nlo (Nat.cast_nonneg c) cl (raw (.inr ⟨save,even⟩)) less fee fp jp b
  have bound : (1/2-1/242)*(N : ℝ)^2 ≤ ((RootPart (CrookedMembers F) (c : ℤ)).card : ℝ)+h*N := by
    have extra : 0≤FocalExterior.extra m (Width N L R) := by
      unfold FocalExterior.extra Width
      have rn := (show (R:ℝ)≤N by exact_mod_cast g.right_ground)
      split_ifs <;> linarith only [rn,Nat.cast_nonneg (α:=ℝ) L]
    rcases fit with fit|fit
    · have cap := pay (by norm_num : (0:ℝ)≤5) (by norm_num : (0:ℝ)≤61/250) fit
      dsimp only [q] at cap
      linarith only [obs.1,cap,less,extra]
    · have cap := pay (by norm_num : (0:ℝ)≤4) (by norm_num : (0:ℝ)≤327/500) fit
      dsimp only [q] at cap
      linarith only [obs.2,cap,less,extra]
  have tn : (t:ℝ)≤900 := by exact_mod_cast u
  have tpos := Nat.cast_nonneg (α:=ℝ) t
  have nn := Nat.cast_nonneg (α:=ℝ) N
  let A := (1/2-1/242)-(t:ℝ)/1000+((t:ℝ)/1000)^2/2
  have pos : 0≤A := by dsimp [A]; linarith only [budget,hp]
  have pay := mul_le_mul_of_nonneg_right nlo (mul_nonneg pos nn)
  have rate := mul_lt_mul_of_pos_right budget (show (0:ℝ)<N by linarith only [nlo])
  dsimp only [A] at pay
  intro S hs miss
  have proper : S ⊂ Ground N := Finset.ssubset_iff_subset_ne.mpr
    ⟨g.legal.1 S hs,fun he => miss (he ▸ g.root_mem)⟩
  have smaller : S.card<N := by simpa only [ground_card] using Finset.card_lt_card proper
  have quad := MixedOmitter20258.actual_quadratic (by omega : 2 ≤ N) g.legal hs miss (by omega)
  unfold ShortTransversal20258.rootPrice at quad
  by_contra! bad
  have low : 1000*(S.card:ℝ)≤t*N := by exact_mod_cast bad
  have mono := price_mono (s:=(S.card:ℝ)) (u:=(t:ℝ)*N/1000) (n:=(N:ℝ))
    (by linarith only [low]) (by linarith only [low,nlo,mul_le_mul_of_nonneg_right tn nn])
  linarith only [bound,pay,rate,quad,mono,nlo,mul_nonneg tpos nn]

#print axioms raise
end
end JSP233.SpikeDensity
