module

public import Erdos272.Capacity.N20258.RootObstruction20258
public import Erdos272.Counting.N20258.RootAvoidingSteps20258

@[expose] public section
namespace JSP233.DivisorDensity
open StarCompletion APGeometry APCount41 DenseDeletion40 PrivatePairExistence
open scoped Classical
noncomputable section
set_option autoImplicit false

private theorem price_mono {n s u : ℝ} (su : s ≤ u) (up : s+u+3 ≤ 2*n) :
    s*n-(s^2+3*s)/2 ≤ u*n-(u^2+3*u)/2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr su) (sub_nonneg.mpr up)]

private theorem product_cap {n l b : ℝ} (l0 : 0≤l) (b0 : 0≤b) (span : l+b≤29*n/100) :
    l*b ≤ 841*n^2/40000 := by
  have sq := pow_le_pow_left₀ (add_nonneg l0 b0) span 2
  nlinarith only [sq,sq_nonneg (l-b)]

/-- At fixed fringes the root cost is convex in the root position.
The same endpoint estimate applies twice with different left bounds. -/
private theorem cost_at_root {n l b c u : ℝ} (n0 : 0≤n) (l0 : 0≤l) (b0 : 0≤b)
    (c0 : 0≤c) (cl : c≤l) (left : l≤u) (enough : 4*n/25≤u) (span : l+b≤29*n/100) :
    2*(l-c)*(b+1)+(109/50)*c^2+207*c ≤ (109/50)*u^2+207*u := by
  have fringe := product_cap l0 b0 span
  have lsq := pow_le_pow_left₀ l0 left 2
  have sq := pow_le_pow_left₀ (by linarith only [n0] : 0≤4*n/25) enough 2
  have chord := mul_nonneg c0 (sub_nonneg.mpr cl)
  by_cases h : 0 ≤ (109/50)*l+207-2*(b+1)
  · have up := mul_nonneg h (sub_nonneg.mpr cl)
    nlinarith only [up,chord,lsq,left]
  · have down := mul_nonpos_of_nonneg_of_nonpos c0 (le_of_not_ge h)
    nlinarith only [down,chord,fringe,sq_nonneg n,sq,left,l0]

private theorem reject_nonunit {n l b c : ℝ} (lo : 11000≤n)
    (l0 : 0≤l) (b0 : 0≤b) (c0 : 0≤c) (cl : c≤l) (left : l≤43*n/250) (span : l+b≤29*n/100)
    (obstruction : (1/8-1/242)*n^2 ≤ 44*n+
      2*((31/20)*l*b-c*b+3*(l+b)+10)+(109/50)*c^2+207*c+9100) : False := by
  have n0 : 0≤n := by linarith only [lo]
  have e := cost_at_root n0 l0 b0 c0 cl left (by linarith only [n0]) span
  have fringe := product_cap l0 b0 span
  have nn := mul_le_mul_of_nonneg_right lo n0
  nlinarith only [obstruction,fringe,e,cl,span,lo,nn]

/-- Nonunit APs missing the root cannot occur once the two axis inequalities hold. -/
theorem actual_unit {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 11000 ≤ N) (hi : N < 2^16) (g : RootModel291012.Start N c L R F P T)
    (left : (L : ℝ) ≤ 43*N/250) (width : (L : ℝ)+((N : ℝ)-R) ≤ 29*N/100) :
    ∀ S ∈ F, IsAP S → (c : ℤ) ∉ S → Step S=1 := by
  intro S hs ap miss
  by_contra ne
  have size := RootPreparation20258.actual_omitter_size lo hi g.legal g.near_card g.root hs miss
  have pos := (actual_step ap).1
  have two : (2 : ℤ) ≤ Step S := by exact_mod_cast (show 2 ≤ Step S by omega)
  have sub := g.legal.1 S hs
  have live := isAP_nonempty ap
  have low := (mem_ground N _).mp (sub (low_spec live).1)
  have high := (mem_ground N _).mp (sub (high_spec live).1)
  have span := (ShortAP208.actual_root_position sub ap (by omega) (low_spec live).1).2.2.2
  have sep := mul_le_mul_of_nonneg_left two (Int.natCast_nonneg (S.card-1))
  have half : 2*S.card ≤ N+1 := by omega
  have halfR : 2*(S.card : ℝ) ≤ N+1 := by exact_mod_cast half
  have nlo : (11000 : ℝ) ≤ N := by exact_mod_cast lo
  have quad := MixedOmitter20258.actual_quadratic (by omega : 2 ≤ N) g.legal hs miss (by omega)
  have pay := price_mono (s := (S.card : ℝ)) (u := ((N : ℝ)+1)/2) (n := (N : ℝ))
    (by linarith only [halfR]) (by linarith only [halfR,nlo])
  unfold ShortTransversal20258.rootPrice at quad
  have crooked : ((RootPart (CrookedMembers F) (c : ℤ)).card : ℝ) ≤ (3/8)*(N : ℝ)^2 := by
    linarith only [quad,pay,nlo]
  have obs := RootObstruction20258.actual lo hi g.root_mem g.legal g.near_card g.root
  have q := RootAvoidingSteps20258.actual_progressions lo hi g
  exact reject_nonunit nlo (Nat.cast_nonneg L) (sub_nonneg.mpr (by exact_mod_cast g.right_ground))
    (Nat.cast_nonneg c) (by exact_mod_cast g.root_left.le) left width (by linarith only [obs,q,crooked])

theorem actual_density {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 13000 ≤ N) (hi : N < 2^16) (g : RootModel291012.Start N c L R F P T)
    (left : (L : ℝ) ≤ 43*N/250) (width : (L : ℝ)+((N : ℝ)-R) ≤ 29*N/100) :
    ∀ S ∈ F, (c : ℤ) ∉ S → 61*N < 100*S.card ∧ ((L:ℝ) ≤ 4*N/25 → 5*N < 8*S.card) := by
  have unit := actual_unit (by omega) hi g left width
  have u := RootAvoidingSteps20258.actual_unit_progressions g unit
  have q : ((Avoiders (F.filter IsAP) (c : ℤ)).card : ℝ) ≤ ((L : ℝ)-c)*((N : ℝ)-R+1) := by
    have r : ((Avoiders (F.filter IsAP) (c : ℤ)).card : ℝ) ≤ ((L-c)*(N-R+1) : ℕ) := by
      exact_mod_cast u
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub g.root_left.le,
      Nat.cast_sub g.right_ground] using r
  intro S hs miss
  have nlo : (13000:ℝ)≤N := by exact_mod_cast lo
  have proper : S ⊂ Ground N := Finset.ssubset_iff_subset_ne.mpr
    ⟨g.legal.1 S hs,fun he => miss (he ▸ g.root_mem)⟩
  have smaller : S.card<N := by simpa only [ground_card] using Finset.card_lt_card proper
  have quad := MixedOmitter20258.actual_quadratic (by omega : 2 ≤ N) g.legal hs miss (by omega)
  unfold ShortTransversal20258.rootPrice at quad
  have obs := RootObstruction20258.actual (by omega : 11000 ≤ N) hi g.root_mem g.legal g.near_card g.root
  have cost {v : ℝ} := cost_at_root (u:=v) (Nat.cast_nonneg (α:=ℝ) N) (Nat.cast_nonneg L)
    (sub_nonneg.mpr (show (R:ℝ)≤N by exact_mod_cast g.right_ground)) (Nat.cast_nonneg c)
    (show (c:ℝ)≤L by exact_mod_cast g.root_left.le)
  have nn := mul_le_mul_of_nonneg_right nlo (Nat.cast_nonneg (α:=ℝ) N)
  constructor
  · by_contra! h
    have sm : 100*(S.card:ℝ)≤61*N := by exact_mod_cast h
    have pay := price_mono (s:=(S.card:ℝ)) (u:=61*(N:ℝ)/100) (n:=(N:ℝ))
      (by linarith only [sm]) (by linarith only [sm,nlo])
    have e := cost left (by linarith only [nlo]) width
    nlinarith only [obs,q,quad,pay,e,nlo,nn]
  · intro later
    by_contra! h
    have sm : 8*(S.card:ℝ)≤5*N := by exact_mod_cast h
    have pay := price_mono (s:=(S.card:ℝ)) (u:=5*(N:ℝ)/8) (n:=(N:ℝ))
      (by linarith only [sm]) (by linarith only [sm,nlo])
    have e := cost later le_rfl width
    nlinarith only [obs,q,quad,pay,e,nlo,nn]

#print axioms actual_unit
#print axioms actual_density
end
end JSP233.DivisorDensity
