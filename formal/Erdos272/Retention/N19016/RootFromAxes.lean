module

public import Erdos272.Capacity.N20258.RootObstruction20258
public import Erdos272.Counting.N20258.RootAvoidingSteps20258

@[expose] public section
namespace JSP233.RootFromAxes
open StarCompletion APGeometry APCount41 DenseDeletion40 PrivatePairExistence
open scoped Classical
noncomputable section
set_option autoImplicit false

private theorem price_mono {n s u : ℝ} (su : s ≤ u) (up : s+u+3 ≤ 2*n) :
    s*n-(s^2+3*s)/2 ≤ u*n-(u^2+3*u)/2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr su) (sub_nonneg.mpr up)]

private theorem product_cap {n l b : ℝ} (l0 : 0 ≤ l) (b0 : 0 ≤ b) (width : l+b ≤ n/4) :
    l*b ≤ n^2/64 := by
  have h := mul_nonneg (sub_nonneg.mpr width) (show 0 ≤ n/4+(l+b) by linarith only [width,l0,b0])
  nlinarith only [h,sq_nonneg (l-b)]

private theorem reject_nonunit {n l b c : ℝ} (lo : 11000 ≤ n)
    (l0 : 0 ≤ l) (b0 : 0 ≤ b) (c0 : 0 ≤ c) (cl : c ≤ l) (left : l ≤ n/6) (width : l+b ≤ n/4)
    (obstruction : (1/8-1/242)*n^2 ≤ 44*n+
      2*((31/20)*l*b-c*b+3*(l+b)+10)+(109/50)*c^2+207*c+9100) : False := by
  have fringe := product_cap l0 b0 width
  have csq := mul_nonneg (show 0 ≤ n/6-c by linarith only [cl,left])
    (show 0 ≤ n/6+c by linarith only [lo,c0])
  have nn := mul_le_mul_of_nonneg_right lo (show 0 ≤ n by linarith only [lo])
  nlinarith only [obstruction,fringe,csq,mul_nonneg c0 b0,left,cl,width,lo,nn]

/-- The contribution of the actual root lies below the larger endpoint contribution.
At the left endpoint use the product of the two fringes; at the right endpoint
the interval term vanishes. -/
private theorem cost_at_root {n l b c : ℝ} (n0 : 0 ≤ n) (l0 : 0 ≤ l) (b0 : 0 ≤ b)
    (c0 : 0 ≤ c) (cl : c ≤ l) (left : l ≤ n/6) (width : l+b ≤ n/4) :
    2*(l-c)*(b+1)+(109/50)*c^2+207*c ≤ (109/1800)*n^2+(69/2)*n := by
  have fringe := product_cap l0 b0 width
  have lsq := mul_nonneg (sub_nonneg.mpr left) (show 0 ≤ n/6+l by linarith only [n0,l0])
  have chord := mul_nonneg c0 (sub_nonneg.mpr cl)
  by_cases h : 0 ≤ (109/50)*l+207-2*(b+1)
  · have up := mul_nonneg h (sub_nonneg.mpr cl)
    nlinarith only [up,chord,lsq,left]
  · have down := mul_nonpos_of_nonneg_of_nonpos c0 (le_of_not_ge h)
    nlinarith only [down,chord,fringe,sq_nonneg n,left,n0]

/-- Nonunit APs missing the root cannot occur once the two axis inequalities hold. -/
theorem actual_unit {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 11000 ≤ N) (hi : N < 2^16) (g : RootModel291012.Start N c L R F P T)
    (left : (L : ℝ) ≤ N/6) (width : (L : ℝ)+((N : ℝ)-R) ≤ N/4) :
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

/-- The linear term in the omitter price is retained. The numerical cutoff is for
this recovery step given its two geometric hypotheses. -/
theorem actual_density {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 13906 ≤ N) (hi : N < 2^16) (g : RootModel291012.Start N c L R F P T)
    (left : (L : ℝ) ≤ N/6) (width : (L : ℝ)+((N : ℝ)-R) ≤ N/4) :
    ∀ S ∈ F, (c : ℤ) ∉ S → 5*N < 8*S.card := by
  have unit := actual_unit (by omega) hi g left width
  have u := RootAvoidingSteps20258.actual_unit_progressions g unit
  have q : ((Avoiders (F.filter IsAP) (c : ℤ)).card : ℝ) ≤ ((L : ℝ)-c)*((N : ℝ)-R+1) := by
    have r : ((Avoiders (F.filter IsAP) (c : ℤ)).card : ℝ) ≤ ((L-c)*(N-R+1) : ℕ) := by
      exact_mod_cast u
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub g.root_left.le,
      Nat.cast_sub g.right_ground] using r
  intro S hs miss
  by_contra h
  have smallR : 8*(S.card : ℝ) ≤ 5*N := by exact_mod_cast (show 8*S.card ≤ 5*N by omega)
  have nlo : (13906 : ℝ) ≤ N := by exact_mod_cast lo
  have quad := MixedOmitter20258.actual_quadratic (by omega : 2 ≤ N) g.legal hs miss (by omega)
  have pay := price_mono (s := (S.card : ℝ)) (u := 5*(N : ℝ)/8) (n := (N : ℝ))
    (by linarith only [smallR]) (by linarith only [smallR,nlo])
  unfold ShortTransversal20258.rootPrice at quad
  have obs := RootObstruction20258.actual (by omega : 11000 ≤ N) hi g.root_mem g.legal g.near_card g.root
  have cost := cost_at_root (Nat.cast_nonneg N) (Nat.cast_nonneg L)
    (sub_nonneg.mpr (by exact_mod_cast g.right_ground)) (Nat.cast_nonneg c)
    (by exact_mod_cast g.root_left.le) left width
  have nn := mul_le_mul_of_nonneg_right nlo (Nat.cast_nonneg (α := ℝ) N)
  nlinarith only [obs,q,quad,pay,cost,nlo,nn]

#print axioms actual_unit
#print axioms actual_density
end
end JSP233.RootFromAxes
