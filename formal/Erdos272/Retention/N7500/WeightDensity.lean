module

public import Erdos272.Retention.N7500.WeightRoot
public import Erdos272.Retention.N10000.SpacingDensity

@[expose] public section
namespace JSP233.WeightDensity
open StarCompletion APGeometry APCount41 DenseDeletion40 PrivatePairExistence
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

theorem initial {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 7500 ≤ N) (hi : N < 2^16) (g : RootModel291012.Start N c L R F P T)
    (left : (L : ℝ) ≤ 221*N/1000) (width : (L : ℝ)+((N : ℝ)-R) ≤ 372*N/1000) :
    ∀ S ∈ F, (c:ℤ)∉S → 22*N < 50*S.card ∧ ((L:ℝ)≤199*N/1000 → (L:ℝ)+((N:ℝ)-R)≤335*N/1000 → N+1 < 2*S.card) := by
  intro S hs miss
  have nlo : (7500 : ℝ) ≤ N := by exact_mod_cast lo
  have proper : S ⊂ Ground N := Finset.ssubset_iff_subset_ne.mpr
    ⟨g.legal.1 S hs,fun he => miss (he ▸ g.root_mem)⟩
  have smaller : S.card<N := by simpa only [ground_card] using Finset.card_lt_card proper
  have quad := MixedOmitter20258.actual_quadratic (by omega : 2 ≤ N) g.legal hs miss (by omega)
  unfold ShortTransversal20258.rootPrice at quad
  have obs := WeightObstruction.actual (by omega) hi g.root_mem g.legal g.near_card g.root
  have q := WeightRoot.actual_progressions (by omega) hi g
  have rn : (R:ℝ)≤N := by exact_mod_cast g.right_ground
  have cost {u v : ℝ} := cost_at_root (u:=u) (v:=v) (Nat.cast_nonneg L) (sub_nonneg.mpr rn)
    (Nat.cast_nonneg c) (show (c:ℝ)≤L by exact_mod_cast g.root_left.le)
  have cl : (c:ℝ)≤L := by exact_mod_cast g.root_left.le
  have nn := mul_le_mul_of_nonneg_right nlo (Nat.cast_nonneg (α:=ℝ) N)
  constructor
  · by_contra! h
    have small : 50*(S.card:ℝ)≤22*N := by exact_mod_cast h
    have pay := price_mono (s:=(S.card:ℝ)) (u:=22*(N:ℝ)/50) (n:=(N:ℝ))
      (by linarith only [small]) (by linarith only [small,nlo])
    obtain ⟨cross,e|e⟩ := cost left width <;>
      nlinarith only [obs,quad,pay,q,nlo,nn,e,cross,width,cl]
  · intro narrow span
    by_contra! h
    have small : 2*(S.card:ℝ)≤N+1 := by exact_mod_cast h
    have pay := price_mono (s:=(S.card:ℝ)) (u:=((N:ℝ)+1)/2) (n:=(N:ℝ))
      (by linarith only [small]) (by linarith only [small,nlo])
    obtain ⟨cross,e|e⟩ := cost narrow span <;>
      nlinarith only [obs,quad,pay,q,nlo,nn,e,cross,width,cl]

theorem actual_density {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 7500 ≤ N) (hi : N < 2^16) (g : RootModel291012.Start N c L R F P T)
    (left : (L : ℝ) ≤ 176*N/1000) (width : (L : ℝ)+((N : ℝ)-R) ≤ 297*N/1000)
    (unit : ∀ S ∈ F, IsAP S → (c:ℤ)∉S → Step S=1) :
    ∀ S ∈ F, (c : ℤ) ∉ S → 61*N < 100*S.card ∧ ((L:ℝ) ≤ 161*N/1000 → (L:ℝ)+((N:ℝ)-R) ≤ 272*N/1000 → 636*N < 1000*S.card) := by
  have u := RootAvoidingSteps20258.actual_unit_progressions g unit
  have q : ((Avoiders (F.filter IsAP) (c : ℤ)).card : ℝ) ≤ ((L : ℝ)-c)*((N : ℝ)-R+1) := by
    have r : ((Avoiders (F.filter IsAP) (c : ℤ)).card : ℝ) ≤ ((L-c)*(N-R+1) : ℕ) := by
      exact_mod_cast u
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub g.root_left.le,
      Nat.cast_sub g.right_ground] using r
  intro S hs miss
  have nlo : (7500:ℝ)≤N := by exact_mod_cast lo
  have proper : S ⊂ Ground N := Finset.ssubset_iff_subset_ne.mpr
    ⟨g.legal.1 S hs,fun he => miss (he ▸ g.root_mem)⟩
  have smaller : S.card<N := by simpa only [ground_card] using Finset.card_lt_card proper
  have quad := MixedOmitter20258.actual_quadratic (by omega : 2 ≤ N) g.legal hs miss (by omega)
  unfold ShortTransversal20258.rootPrice at quad
  have obs := WeightObstruction.actual (by omega : 7500 ≤ N) hi g.root_mem g.legal g.near_card g.root
  have cost {u v : ℝ} := cost_at_root (u:=u) (v:=v) (Nat.cast_nonneg L)
    (sub_nonneg.mpr (show (R:ℝ)≤N by exact_mod_cast g.right_ground)) (Nat.cast_nonneg c)
    (show (c:ℝ)≤L by exact_mod_cast g.root_left.le)
  have nn := mul_le_mul_of_nonneg_right nlo (Nat.cast_nonneg (α:=ℝ) N)
  constructor
  · by_contra! h
    have sm : 100*(S.card:ℝ)≤61*N := by exact_mod_cast h
    have pay := price_mono (s:=(S.card:ℝ)) (u:=61*(N:ℝ)/100) (n:=(N:ℝ))
      (by linarith only [sm]) (by linarith only [sm,nlo])
    obtain ⟨_,e|e⟩ := cost left width <;>
      nlinarith only [obs,q,quad,pay,e,nlo,nn]
  · intro later tight
    by_contra! h
    have sm : 1000*(S.card:ℝ)≤636*N := by exact_mod_cast h
    have pay := price_mono (s:=(S.card:ℝ)) (u:=636*(N:ℝ)/1000) (n:=(N:ℝ))
      (by linarith only [sm]) (by linarith only [sm,nlo])
    obtain ⟨_,e|e⟩ := cost later tight <;>
      nlinarith only [obs,q,quad,pay,e,nlo,nn]

#print axioms actual_density
end
end JSP233.WeightDensity
