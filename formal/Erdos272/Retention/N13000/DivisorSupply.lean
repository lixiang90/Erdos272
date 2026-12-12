module

public import Erdos272.Retention.N13906.FringeSupply

@[expose] public section
namespace JSP233.DivisorSupplyProfile
open ShortSupplyProfile20258 FringeSupplyProfile
noncomputable section
set_option autoImplicit false

private def budget : Estimate := ⟨13000,633/50,5843/100,1133/100,2,872⟩

theorem of_early {N c L b : ℕ} (hn : 13000 ≤ N) (hc : c ≤ L)
    (hp : alpha*(L : ℝ)^2-kappa*c*b+(b : ℝ)^2/2 ≤ (633/50)*N+(5843/100)*L+(1133/100)*b-2*c+872) :
    Gates N c L b := by
  apply of_estimate budget (by dsimp [budget]; exact_mod_cast hn) hc
  · dsimp only [budget,Estimate.value]
    linarith only [hp]
  · intro o ho
    simp only [objectives,List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num [Estimate.valid,Estimate.margin,budget,prefixLow,prefixMid,prefixHigh,
        longLow,longMid,longHigh,wide,alpha,kappa]

end
end JSP233.DivisorSupplyProfile

namespace JSP233.DivisorRootSupply
open StarCompletion APGeometry APCount41 APPrepare49 PreparedClasses50
open HarmonicAbel29 LocalRecovery208 CovarianceFamily214 RootModel291012
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem actual_gates {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 13000 ≤ N) (hi : N < 2^14) (g : Start N c L R F P T)
    (left : 6*L < N) (count : (Omitted N c F).card+1 ≤ L+(N-R))
    (unit : ∀ S ∈ F, IsAP S → (c : ℤ) ∉ S → Step S=1) :
    ShortSupplyProfile20258.Gates N c L (N-R) := by
  let G := GenericRecovery291012.Readded N 12 F (c : ℤ)
  have sub : G ⊆ F := Finset.sdiff_subset
  have legal : Legal (Ground N) G :=
    ⟨fun S hS => g.legal.1 S (sub hS),fun S hS T hT => g.legal.2 S (sub hS) T (sub hT)⟩
  have small := ActualPreparation208.actual_small_AP_cut_count (by omega : 19 ≤ N) legal
  have smallR : ((SmallAP G).card : ℝ) ≤ 2*N+0 := by
    exact_mod_cast (show (SmallAP G).card ≤ 2*N+0 by omega)
  have ex := RootedExterior20258.actual (L := L) g.right_ground legal (fun S hS => unit S (sub hS))
  let b : ℝ := (N : ℝ)-R
  let adj := (129/200 : ℝ)*((c : ℝ)-L)*b
  have cL : (c : ℝ) ≤ L := by exact_mod_cast g.root_left.le
  have adjBound : ((EX (PreparedAP G c L) R).card : ℝ) ≤
      (129/200 : ℝ)*L*((N : ℝ)-R)+Width N L R*Harmonic N+N-
      0*N-0*Width N L R+adj := by
    dsimp only [Width,adj,b]
    have harm := mul_le_mul_of_nonneg_right cL (harmonic_nonneg N)
    linarith only [ex,harm]
  have raw := RawProfile67702.actual_raw_with_bounds g (by omega : 19 ≤ N)
    (by omega : N ≤ 720896) smallR adjBound
  have rn : (R : ℝ) ≤ N := by exact_mod_cast g.right_ground
  have hn : Harmonic N ≤ 1033/100 :=
    (HarmonicSharp39.actual_harmonic_tight N 14 hi).trans (by norm_num)
  have nterm := mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) N)
  have wterm := mul_le_mul_of_nonneg_left hn
    (add_nonneg (Nat.cast_nonneg (α := ℝ) L) (sub_nonneg.mpr rn))
  have cl := g.root_left
  have coef : DyadicWidth20258.coefficient L ≤ 461/10 :=
    (DenseAxes.coefficient_at (by omega : 1≤L) (show L<2^12 by omega)).trans (by norm_num)
  have lterm := mul_le_mul_of_nonneg_left coef
    (Nat.cast_nonneg (α := ℝ) L)
  have e : ((Omitted N c F).card : ℝ)+1 ≤ L+((N : ℝ)-R) := by
    have h : ((Omitted N c F).card : ℝ)+1 ≤ (L : ℝ)+(N-R : ℕ) := by exact_mod_cast count
    simpa only [Nat.cast_sub g.right_ground] using h
  apply DivisorSupplyProfile.of_early lo cl.le
  rw [Nat.cast_sub g.right_ground]
  dsimp only [ShortSupplyProfile20258.alpha,ShortSupplyProfile20258.kappa]
  dsimp only [Recovery208.WidthProfile,MiddleCost,CovarianceScalar213.Polynomial,
    GeometryCost,Width,adj,b] at raw
  unfold DyadicWidth20258.coefficient at lterm
  linarith only [raw,nterm,wterm,lterm,e,rn,Nat.cast_nonneg (α := ℝ) N,
    Nat.cast_nonneg (α := ℝ) L,Nat.cast_nonneg (α := ℝ) c]

#print axioms actual_gates
end
end JSP233.DivisorRootSupply
