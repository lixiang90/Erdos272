module

public import Erdos272.Retention.N10000.SpacingObstruction
public import Erdos272.Retention.N10000.SpacingRoot
public import Erdos272.Retention.N11000.SourceDensity

@[expose] public section
namespace JSP233.SpacingDensity
open StarCompletion APGeometry APCount41 DenseDeletion40 PrivatePairExistence
open scoped Classical
noncomputable section
set_option autoImplicit false

private theorem price_mono {n s u : ℝ} (su : s ≤ u) (up : s+u+3 ≤ 2*n) :
    s*n-(s^2+3*s)/2 ≤ u*n-(u^2+3*u)/2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr su) (sub_nonneg.mpr up)]

private theorem product_cap {n l b : ℝ} (l0 : 0≤l) (b0 : 0≤b) (span : l+b≤17*n/50) :
    l*b ≤ 289*n^2/10000 := by
  have sq := pow_le_pow_left₀ (add_nonneg l0 b0) span 2
  nlinarith only [sq,sq_nonneg (l-b)]

/-- At fixed fringes the root cost is convex in the root position.
The same endpoint estimate applies twice with different left bounds. -/
private theorem cost_at_root {l b c u : ℝ} (l0 : 0≤l) (b0 : 0≤b)
    (c0 : 0≤c) (cl : c≤l) (left : l≤u) (span : l+b≤2*u) :
    2*(l-c)*(b+1)+(109/50)*c^2+207*c ≤ (109/50)*u^2+207*u := by
  have span2 := pow_le_pow_left₀ (add_nonneg l0 b0) span 2
  have fringe : l*b≤u^2 := by nlinarith only [span2,sq_nonneg (l-b)]
  have lsq := pow_le_pow_left₀ l0 left 2
  have chord := mul_nonneg c0 (sub_nonneg.mpr cl)
  by_cases h : 0 ≤ (109/50)*l+207-2*(b+1)
  · have up := mul_nonneg h (sub_nonneg.mpr cl)
    nlinarith only [up,chord,lsq,left]
  · have down := mul_nonpos_of_nonneg_of_nonpos c0 (le_of_not_ge h)
    nlinarith only [down,chord,fringe,sq_nonneg u,left,l0]

theorem initial {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 10000 ≤ N) (hi : N < 2^16) (g : RootModel291012.Start N c L R F P T)
    (left : (L : ℝ) ≤ N/5) (width : (L : ℝ)+((N : ℝ)-R) ≤ 17*N/50) :
    ∀ S ∈ F, (c:ℤ)∉S → 23*N < 50*S.card ∧ ((L:ℝ)≤17*N/100 → N+1 < 2*S.card) := by
  intro S hs miss
  have nlo : (10000 : ℝ) ≤ N := by exact_mod_cast lo
  have proper : S ⊂ Ground N := Finset.ssubset_iff_subset_ne.mpr
    ⟨g.legal.1 S hs,fun he => miss (he ▸ g.root_mem)⟩
  have smaller : S.card<N := by simpa only [ground_card] using Finset.card_lt_card proper
  have quad := MixedOmitter20258.actual_quadratic (by omega : 2 ≤ N) g.legal hs miss (by omega)
  unfold ShortTransversal20258.rootPrice at quad
  have obs := SpacingObstruction.actual (by omega) hi g.root_mem g.legal g.near_card g.root
  have q := SpacingRoot.actual_progressions (by omega) hi g
  have rn : (R:ℝ)≤N := by exact_mod_cast g.right_ground
  have cost {u : ℝ} := cost_at_root (u:=u) (Nat.cast_nonneg L) (sub_nonneg.mpr rn)
    (Nat.cast_nonneg c) (show (c:ℝ)≤L by exact_mod_cast g.root_left.le)
  have cross := product_cap (Nat.cast_nonneg (α:=ℝ) L) (sub_nonneg.mpr rn) width
  have cl : (c:ℝ)≤L := by exact_mod_cast g.root_left.le
  have nn := mul_le_mul_of_nonneg_right nlo (Nat.cast_nonneg (α:=ℝ) N)
  constructor
  · by_contra! h
    have small : 50*(S.card:ℝ)≤23*N := by exact_mod_cast h
    have pay := price_mono (s:=(S.card:ℝ)) (u:=23*(N:ℝ)/50) (n:=(N:ℝ))
      (by linarith only [small]) (by linarith only [small,nlo])
    have e := cost left (by linarith only [width,nlo])
    nlinarith only [obs,quad,pay,q,nlo,nn,e,cross,width,cl]
  · intro narrow
    by_contra! h
    have small : 2*(S.card:ℝ)≤N+1 := by exact_mod_cast h
    have pay := price_mono (s:=(S.card:ℝ)) (u:=((N:ℝ)+1)/2) (n:=(N:ℝ))
      (by linarith only [small]) (by linarith only [small,nlo])
    have e := cost narrow (by linarith only [width])
    nlinarith only [obs,quad,pay,q,nlo,nn,e,cross,width,cl]

theorem actual_density {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 10000 ≤ N) (hi : N < 2^16) (g : RootModel291012.Start N c L R F P T)
    (left : (L : ℝ) ≤ 17*N/100) (width : (L : ℝ)+((N : ℝ)-R) ≤ 17*N/50)
    (unit : ∀ S ∈ F, IsAP S → (c:ℤ)∉S → Step S=1) :
    ∀ S ∈ F, (c : ℤ) ∉ S → 61*N < 100*S.card ∧ ((L:ℝ) ≤ 3*N/20 → (L:ℝ)+((N:ℝ)-R) ≤ N/4 → 5*N < 8*S.card) := by
  have u := RootAvoidingSteps20258.actual_unit_progressions g unit
  have q : ((Avoiders (F.filter IsAP) (c : ℤ)).card : ℝ) ≤ ((L : ℝ)-c)*((N : ℝ)-R+1) := by
    have r : ((Avoiders (F.filter IsAP) (c : ℤ)).card : ℝ) ≤ ((L-c)*(N-R+1) : ℕ) := by
      exact_mod_cast u
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub g.root_left.le,
      Nat.cast_sub g.right_ground] using r
  intro S hs miss
  have nlo : (10000:ℝ)≤N := by exact_mod_cast lo
  have proper : S ⊂ Ground N := Finset.ssubset_iff_subset_ne.mpr
    ⟨g.legal.1 S hs,fun he => miss (he ▸ g.root_mem)⟩
  have smaller : S.card<N := by simpa only [ground_card] using Finset.card_lt_card proper
  have quad := MixedOmitter20258.actual_quadratic (by omega : 2 ≤ N) g.legal hs miss (by omega)
  unfold ShortTransversal20258.rootPrice at quad
  have obs := SpacingObstruction.actual (by omega : 9000 ≤ N) hi g.root_mem g.legal g.near_card g.root
  have cost {v : ℝ} := cost_at_root (u:=v) (Nat.cast_nonneg L)
    (sub_nonneg.mpr (show (R:ℝ)≤N by exact_mod_cast g.right_ground)) (Nat.cast_nonneg c)
    (show (c:ℝ)≤L by exact_mod_cast g.root_left.le)
  have nn := mul_le_mul_of_nonneg_right nlo (Nat.cast_nonneg (α:=ℝ) N)
  constructor
  · by_contra! h
    have sm : 100*(S.card:ℝ)≤61*N := by exact_mod_cast h
    have pay := price_mono (s:=(S.card:ℝ)) (u:=61*(N:ℝ)/100) (n:=(N:ℝ))
      (by linarith only [sm]) (by linarith only [sm,nlo])
    have e := cost left (by linarith only [width])
    nlinarith only [obs,q,quad,pay,e,nlo,nn]
  · intro later tight
    by_contra! h
    have sm : 8*(S.card:ℝ)≤5*N := by exact_mod_cast h
    have pay := price_mono (s:=(S.card:ℝ)) (u:=5*(N:ℝ)/8) (n:=(N:ℝ))
      (by linarith only [sm]) (by linarith only [sm,nlo])
    have e := cost later (by linarith only [nlo,tight])
    nlinarith only [obs,q,quad,pay,e,nlo,nn]

#print axioms actual_density
end
end JSP233.SpacingDensity
