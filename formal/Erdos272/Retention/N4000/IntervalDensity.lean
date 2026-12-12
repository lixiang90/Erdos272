module

public import Erdos272.Retention.N4000.IntervalProfile
public import Erdos272.Counting.N4000.IntervalObstruction
public import Erdos272.Retention.N10000.SpacingDensity

@[expose] public section
namespace JSP233.IntervalDensity
open StarCompletion APGeometry APCount41 APPrepare49 DenseDeletion40 PrivatePairExistence
open scoped Classical
noncomputable section
set_option autoImplicit false

private theorem price_mono {n s u : ℝ} (su : s ≤ u) (up : s+u+3 ≤ 2*n) :
    s*n-(s^2+3*s)/2 ≤ u*n-(u^2+3*u)/2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr su) (sub_nonneg.mpr up)]

/-- The cost as a function of c is convex. At c=0 we pay a product of
fringes, and at c=L the new height bound suffices. -/
private theorem cost_at_root {l b c u v : ℝ} (l0 : 0≤l) (b0 : 0≤b)
    (c0 : 0≤c) (cl : c≤l) (left : l≤u) (span : l+b≤v) :
    let debt := (5/2)*(l-c)*(b+1)+(79/50)*c^2+254*c
    l*b≤v^2/4 ∧ (debt≤(79/50)*u^2+254*u ∨ debt≤(5/8)*v^2+(5/2)*u) := by
  have sq := pow_le_pow_left₀ (add_nonneg l0 b0) span 2
  have fringe : l*b≤v^2/4 := by nlinarith only [sq,sq_nonneg (l-b)]
  have chord := mul_nonneg c0 (sub_nonneg.mpr cl)
  refine ⟨fringe,?_⟩
  by_cases h : 0 ≤ (79/50)*l+254-(5/2)*(b+1)
  · have up := mul_nonneg h (sub_nonneg.mpr cl)
    left
    nlinarith only [up,chord,pow_le_pow_left₀ l0 left 2,left]
  · have down := mul_nonpos_of_nonneg_of_nonpos c0 (le_of_not_ge h)
    right
    nlinarith only [down,chord,fringe,left]

set_option maxHeartbeats 400000 in
theorem initial {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 4000 ≤ N) (hi : N < 2^13) (g : RootModel291012.Start N c L R F P T)
    (left : (L : ℝ) ≤ 328*N/1000) (width : (L : ℝ)+((N : ℝ)-R) ≤ 554*N/1000) :
    ∀ S ∈ F, (c:ℤ)∉S → 201*N < 1000*S.card := by
  intro S hs miss
  have nlo : (4000 : ℝ) ≤ N := by exact_mod_cast lo
  have proper : S ⊂ Ground N := Finset.ssubset_iff_subset_ne.mpr
    ⟨g.legal.1 S hs,fun he => miss (he ▸ g.root_mem)⟩
  have smaller : S.card<N := by simpa only [ground_card] using Finset.card_lt_card proper
  have quad := MixedOmitter20258.actual_quadratic (by omega : 2 ≤ N) g.legal hs miss (by omega)
  unfold ShortTransversal20258.rootPrice at quad
  have obs := (IntervalObstruction.actual (by omega) hi g.root_mem g.legal g.near_card g.root).1
  have q := RowRoot.actual_progressions 11 (14/25) (Or.inl ⟨rfl,rfl⟩) g
    (fun _ hs ap miss => IntervalRoot.actual_step_le_eleven lo (by omega) g.legal g.near_card g.root hs ap miss)
  have rn : (R:ℝ)≤N := by exact_mod_cast g.right_ground
  have cost {u v : ℝ} := cost_at_root (u:=u) (v:=v) (Nat.cast_nonneg L) (sub_nonneg.mpr rn)
    (Nat.cast_nonneg c) (show (c:ℝ)≤L by exact_mod_cast g.root_left.le)
  have cl : (c:ℝ)≤L := by exact_mod_cast g.root_left.le
  have nn := mul_le_mul_of_nonneg_right nlo (Nat.cast_nonneg (α:=ℝ) N)
  by_contra! h
  have small : 1000*(S.card:ℝ)≤201*N := by exact_mod_cast h
  have pay := price_mono (s:=(S.card:ℝ)) (u:=201*(N:ℝ)/1000) (n:=(N:ℝ))
    (by linarith only [small]) (by linarith only [small,nlo])
  obtain ⟨cross,e|e⟩ := cost left width <;>
    nlinarith only [obs,quad,pay,q,nlo,nn,e,cross,width,cl]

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

/-- A single inequality gives the density certificate at each stage. -/
theorem raise {N c L R m t : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ} {z e w h : ℝ}
    (lo : 4000≤N) (hi : N<5000) (g : RootModel291012.Start N c L R F P T)
    (small : L<2^11) (coef : DyadicWidth20258.coefficient L≤207/5)
    (spec : IntervalExterior.Spec m z) (steps : ∀ S∈F, IsAP S → (c:ℤ)∉S → Step S≤m)
    (less : ((RootModel291012.Omitted N c F).card:ℝ)+
      IntervalExterior.extra m (RootModel291012.Width N L R)≤e*N)
    (fit : IntervalSquare.Fits z e w h) (u : t≤900)
    (budget : h+32+6*e+29/4 < 4000*((1/2-1/242)-(t:ℝ)/1000+((t:ℝ)/1000)^2/2)) :
    ∀ S∈F,(c:ℤ)∉S → t*N<1000*S.card := by
  have nlo : (4000:ℝ)≤N := by exact_mod_cast lo
  have gates := IntervalProfile.early lo hi g spec steps small coef
  have fee := IntervalExterior.actual_progressions m z spec g steps
  have cap := IntervalSquare.charge nlo (Nat.cast_nonneg c)
    (by exact_mod_cast g.root_left.le : (c:ℝ)≤L) gates less fee fit
  have obs := (IntervalObstruction.actual lo (by omega) g.root_mem g.legal g.near_card g.root).2.2
  have tn : (t:ℝ)≤900 := by exact_mod_cast u
  have tpos := Nat.cast_nonneg (α:=ℝ) t
  have nn := Nat.cast_nonneg (α:=ℝ) N
  have extra : 0≤IntervalExterior.extra m (RootModel291012.Width N L R) := by
    unfold IntervalExterior.extra RootModel291012.Width
    have rn := (show (R:ℝ)≤N by exact_mod_cast g.right_ground)
    split <;> linarith only [rn,Nat.cast_nonneg (α:=ℝ) L]
  have less' := le_trans (le_add_of_nonneg_right extra) less
  have ep : 0≤e := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans less') (by linarith only [nlo])
  have wp := fit.1
  have hp : 0≤h := le_trans (by positivity : (0:ℝ)≤w*(21/2+e)) fit.2.1
  let A := (1/2-1/242)-(t:ℝ)/1000+((t:ℝ)/1000)^2/2
  have pos : 0≤A := by dsimp [A]; linarith only [budget,hp,ep]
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
  linarith only [obs,less',cap,pay,rate,quad,mono,nlo,mul_nonneg tpos nn]

theorem fewer {N t : ℕ} {v : ℝ} (tn : 100≤t) (ok : 0≤v ∧ (4000000:ℝ)≤6*v*t^2)  {F A : Finset (Finset ℤ)} (lo : 4000≤N) (hi : N<2^16)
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
    apply le_trans _ (IntervalAvoiders.pool (by omega : N≤2^18)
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
end JSP233.IntervalDensity
