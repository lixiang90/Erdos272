module

public import Erdos272.Retention.N3400.CoverProfile
public import Erdos272.Counting.N3400.CoverObstruction
public import Erdos272.Retention.N10000.SpacingDensity

@[expose] public section
namespace JSP233.CoverDensity
open StarCompletion APGeometry APCount41 APPrepare49 DenseDeletion40 PrivatePairExistence
open scoped Classical
noncomputable section
set_option autoImplicit false

private theorem price_mono {n s u : ℝ} (su : s ≤ u) (up : s+u+3 ≤ 2*n) :
    s*n-(s^2+3*s)/2 ≤ u*n-(u^2+3*u)/2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr su) (sub_nonneg.mpr up)]

theorem step {N c L R m : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (g : RootModel291012.Start N c L R F P T)
    (large : ∀ S∈F,(c:ℤ)∉S → 2≤S.card ∧ N+m<(m+1)*S.card) :
    ∀ S∈F, IsAP S → (c:ℤ)∉S → Step S≤m := by
  intro S hs ap miss
  obtain ⟨two,big⟩ := large S hs miss
  have ne := isAP_nonempty ap
  have sub := g.legal.1 S hs
  have low := (mem_ground N _).mp (sub (low_spec ne).1)
  have high := (mem_ground N _).mp (sub (high_spec ne).1)
  have span := (ShortAP208.actual_root_position sub ap two (low_spec ne).1).2.2.2
  by_contra! h
  have h1 := Nat.mul_le_mul_left (S.card-1) (show m+1≤Step S from h)
  have h2 : (S.card-1)*Step S ≤ N-1 := by
    have t : ↑((S.card-1)*Step S:ℕ) ≤ ((N-1:ℕ):ℤ) := by rw [Nat.cast_mul]; omega
    exact_mod_cast t
  have eq := congrArg (fun i => (m+1)*i) (show S.card-1+1=S.card by omega)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (m+1) (S.card-1)] at eq
  omega

open RootModel291012 CoverSquare

/-- The first obstruction has a quadratic term in the root. Once the
spacing drops, use the linear obstruction and the parity alternative. -/
def Stage (m : ℕ) (z e h : ℝ) : Prop :=
  (∃ w, Fits z 0 0 e w (h-56) (5/2) 254 (79/50)) ∨
  (∃ w, Fits z 0 0 e w (h-41-6*e) 6 495 0) ∨
  (2≤m ∧ m≤3 ∧ Fine z e (h-41-6*e))

set_option maxHeartbeats 1400000 in
theorem raise {N c L R m t : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ} {z e h : ℝ}
    (lo : 3400≤N) (hi : N<4000) (g : Start N c L R F P T)
    (small : L<2^11) (coef : DyadicWidth20258.coefficient L≤199/5)
    (spec : CoverExterior.Spec m z) (steps : ∀ S∈F, IsAP S → (c:ℤ)∉S → Step S≤m)
    (less : ((Omitted N c F).card:ℝ)+CoverExterior.extra m (Width N L R)≤e*N)
    (fit : Stage m z e h) (u : t≤900) (hp : 0≤h)
    (budget : h < 3400*((1/2-1/242)-(t:ℝ)/1000+((t:ℝ)/1000)^2/2)) :
    ∀ S∈F,(c:ℤ)∉S → t*N<1000*S.card := by
  have nlo : (3400:ℝ)≤N := by exact_mod_cast lo
  let q : ℝ := (Avoiders (F.filter IsAP) (c:ℤ)).card
  have raw {p : ℝ} (gap : p=0 ∨ (m≤3 ∧ p=1/16 ∧ ¬CoverParity.Four F c)) :=
    CoverProfile.early lo (by omega) g gap spec steps small coef
  have cl : (c:ℝ)≤L := by exact_mod_cast g.root_left.le
  have fee : q+0*c*((N:ℝ)-R)/4≤(1+z)*L*((N:ℝ)-R)-c*((N:ℝ)-R)+4*((L:ℝ)+(N-R))+11 := by
    have f := CoverExterior.actual_progressions m z spec g (Nat.zero_le L) (.inl rfl) (by
      intro S hs ap _ _ _
      exact le_trans (by norm_num : ((0:ℕ):ℤ)≤1)
        ((mem_ground N _).mp (g.legal.1 S hs (low_spec (isAP_nonempty ap)).1)).1) steps
    simpa only [q,Nat.cast_zero,zero_mul] using f
  have obs := CoverObstruction.actual lo (by omega) g.root_mem g.legal g.near_card g.root
  have bound : (1/2-1/242)*(N : ℝ)^2 ≤ ((RootPart (CrookedMembers F) (c : ℤ)).card : ℝ)+h*N := by
    rcases fit with ⟨w,s⟩|rest
    · have cap := charge nlo (Nat.cast_nonneg c) cl (raw (.inl rfl)) less fee
        (by norm_num : (0:ℝ)≤5/2) (by norm_num : (0:ℝ)≤79/50) s
      dsimp only [q] at cap
      linarith only [obs.1,cap,nlo]
    have cap : 6*q+495*(c:ℝ)+0*(c:ℝ)^2≤(h-41-6*e)*N := by
      rcases rest with ⟨w,s⟩|⟨m2,m3,⟨w,s⟩,⟨y,b⟩⟩
      · exact charge nlo (Nat.cast_nonneg c) cl (raw (.inl rfl)) less fee (by norm_num) le_rfl s
      by_cases four : CoverParity.Four F c
      · have f := CoverExterior.actual_progressions m z spec g g.root_left.le (.inr m2) (by
          intro S hs ap miss d right
          have cr : (c:ℤ)≤R := by exact_mod_cast g.root_left.le.trans g.left_right
          exact CoverParity.aligned g.legal four hs ap d miss (cr.trans right)) steps
        apply charge nlo (Nat.cast_nonneg c) cl (raw (.inl rfl)) less _ (by norm_num) le_rfl s
        simpa only [q,one_mul] using f
      · exact charge nlo (Nat.cast_nonneg c) cl (raw (.inr ⟨m3,rfl,four⟩)) less fee (by norm_num) le_rfl b
    have extra : 0≤CoverExterior.extra m (Width N L R) := by
      unfold CoverExterior.extra Width
      have rn := (show (R:ℝ)≤N by exact_mod_cast g.right_ground)
      split_ifs <;> linarith only [rn,Nat.cast_nonneg (α:=ℝ) L]
    dsimp only [q] at cap
    linarith only [obs.2.2,cap,nlo,less,extra]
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

theorem fewer {N t : ℕ} {v : ℝ} (tn : 100≤t) (ok : 0≤v ∧ (4000000:ℝ)≤6*v*t^2)  {F A : Finset (Finset ℤ)} (lo : 3400≤N) (hi : N<2^16)
    (legal : Legal (Ground N) F) (sub : A⊆F) (bad : ∀ S∈A, ¬IsAP S)
    (large : ∀ S∈A, t*N<1000*S.card) : (A.card:ℝ)≤v*N := by
  have law : Legal (Ground N) A := ⟨fun S hs => legal.1 S (sub hs),
    fun S hs T ht => legal.2 S (sub hs) T (sub ht)⟩
  have cap := IntrinsicTriples208.actual_capacity law
  rw [ground_card] at cap
  have bound : (∑ S∈A,((IntrinsicTriples208.Pool S).card:ℝ))≤N.choose 3 := by exact_mod_cast cap
  have mass : (A.card:ℝ)*((N:ℝ)^2*((t:ℝ)^2/4000000))≤(N.choose 3:ℝ) := by
    rw [show (A.card:ℝ)*((N:ℝ)^2*((t:ℝ)^2/4000000))=∑ _S∈A,(N:ℝ)^2*((t:ℝ)^2/4000000) by simp]
    apply le_trans _ bound
    apply Finset.sum_le_sum
    intro S hs
    have big := (large S hs).le
    have largeN := Nat.mul_le_mul tn lo
    have nr : (t:ℝ)*N≤1000*S.card := by exact_mod_cast big
    have sq := pow_le_pow_left₀ (by positivity : (0:ℝ)≤(t:ℝ)*N) nr 2
    apply le_trans _ (CoverAvoiders.pool (by omega : N≤2^18)
      (legal.1 S (sub hs)) (bad S hs) (by omega))
    nlinarith only [sq]
  have pos : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  rw [APResidual208.cast_choose_three] at mass
  have cube := mul_le_mul_of_nonneg_right pos (sq_nonneg (N:ℝ))
  have tv : 0<(t:ℝ) := by exact_mod_cast (show 0<t by omega)
  have vp := ok.1
  apply le_of_mul_le_mul_right _ (show 0<(N:ℝ)^2*((t:ℝ)^2/4000000) by positivity)
  change (A.card:ℝ)*_≤_
  nlinarith only [mass,cube,pos,mul_le_mul_of_nonneg_right ok.2 (show 0≤(N:ℝ)^3 by positivity)]

#print axioms raise
end
end JSP233.CoverDensity
