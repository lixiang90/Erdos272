module

public import Erdos272.Retention.N12000.PowerProfile

@[expose] public section
namespace JSP233.PowerSupplyProfile
open ShortSupplyProfile20258 FringeSupplyProfile
noncomputable section
set_option autoImplicit false

private def budget : Estimate := ⟨12000,23/2,1371/25,206/25,1,873⟩

theorem of_early {N c L b : ℕ} (hn : 12000 ≤ N) (hc : c ≤ L)
    (hp : alpha*(L : ℝ)^2-kappa*c*b+(b : ℝ)^2/2 ≤ (23/2)*N+(1371/25)*L+(206/25)*b-c+873) :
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
end JSP233.PowerSupplyProfile

namespace JSP233.PowerRootSupply
open StarCompletion APGeometry APCount41 APPrepare49 PreparedClasses50
open HarmonicAbel29 LocalRecovery208 CovarianceFamily214 RootModel291012
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem actual_gates {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 12000 ≤ N) (hi : N < 2^14) (g : Start N c L R F P T)
    (left : 6*L < N) (count : (Omitted N c F).card+1 ≤ L+(N-R))
    (unit : ∀ S ∈ F, IsAP S → (c : ℤ) ∉ S → Step S=1) :
    ShortSupplyProfile20258.Gates N c L (N-R) := by
  have cl := g.root_left
  have coef : DyadicWidth20258.coefficient L ≤ 461/10 :=
    (DenseAxes.coefficient_at (by omega : 1≤L) (show L<2^12 by omega)).trans (by norm_num)
  have raw := PowerProfile.profile (u:=c) (by omega) hi g cl.le (.inr ⟨rfl,unit⟩) _ coef
  have e : ((Omitted N c F).card : ℝ)+1 ≤ L+((N : ℝ)-R) := by
    have h : ((Omitted N c F).card : ℝ)+1 ≤ (L : ℝ)+(N-R : ℕ) := by exact_mod_cast count
    simpa only [Nat.cast_sub g.right_ground] using h
  apply PowerSupplyProfile.of_early lo cl.le
  rw [Nat.cast_sub g.right_ground]
  dsimp only [ShortSupplyProfile20258.alpha,ShortSupplyProfile20258.kappa]
  dsimp only [Width] at raw
  linarith only [raw,e]

#print axioms actual_gates
end
end JSP233.PowerRootSupply
