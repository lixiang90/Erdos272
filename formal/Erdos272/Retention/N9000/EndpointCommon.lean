module

public import Erdos272.Retention.N9000.EndpointStart
public import Erdos272.Retention.N9000.EndpointProfile
public import Erdos272.Retention.N9000.EndpointAxes
public import Erdos272.Retention.N9000.EndpointSupply
public import Erdos272.Global.N19016.CompressedResult

@[expose] public section
namespace JSP233.EndpointWindow
open StarCompletion DenseDeletion40 RootModel291012
set_option autoImplicit false

/-- First obtain the half-trace count at density above 633/1000.
For a short right fringe use the old quadratic close to the diagonal.
For a longer one, pay the variable part of the harmonic gap with its length. -/
private theorem restore {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 9000≤N) (hi : N<10000) (g : Start N c L R F P T) : F.card≤B N := by
  classical
  obtain ⟨small,leftL,span,unit,density⟩ := EndpointAxes.actual lo hi g
  have iv := RootIntervals20258.actual_intervals g unit
  have omitted : Omitted N c F⊆F := (Finset.filter_subset _ _).trans (actual_deleted_subset N 12 F)
  have paid := HalfTrace94488.actual_high_density_card
    (by have h := g.root_left; omega : 1≤L) g.left_right g.right_ground g.legal omitted
    (fun _ hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.1)
    (RootIntervals20258.actual_core g iv) (by
      intro S hs
      have h := density S (omitted hs) (Finset.mem_filter.mp hs).2
      have bound : 633*(N:ℝ)<1000*S.card := by exact_mod_cast h
      linarith only [bound,span])
  have width : Width N L R=((L+(N-R):ℕ):ℝ) := by simp only [Width,Nat.cast_add,Nat.cast_sub g.right_ground]
  have e : ((Omitted N c F).card:ℝ)+1≤Width N L R := by linarith only [paid]
  have count : (Omitted N c F).card+1≤L+(N-R) := by
    rw [width] at e
    exact_mod_cast e
  have cl := g.root_left
  have coef : DyadicWidth20258.coefficient L ≤ 207/5 :=
    (DenseAxes.coefficient_at (by omega : 1≤L) small).trans (by norm_num)
  have nlo : (9000:ℝ)≤N := by exact_mod_cast lo
  have sharp : (L:ℝ)≤3*N/20 ∧ Width N L R≤(N:ℝ)/4 := by
    by_cases edge : (2:ℝ)*L/5+10≤(N:ℝ)-R
    · have lr : L<R := by
        unfold Width at span
        exact_mod_cast (show (L:ℝ)<R by linarith only [span,nlo])
      have raw := EndpointProfile.profile lo hi lr g unit small edge
      have p : (114959/80000)*(L:ℝ)^2-(329/200)*L*Width N L R+(Width N L R)^2/2 ≤
          (1103/100)*N+23*L+(777/100)*Width N L R+882 := by linarith only [raw,e]
      have w0 : 0≤Width N L R := by rw [width]; positivity
      have ax := EndpointAxes.project nlo (Nat.cast_nonneg _) w0 p (3/20) (1/4)
        (by norm_num [EndpointAxes.Check,EndpointAxes.Test])
      exact ⟨by linarith only [ax.1],by linarith only [ax.2]⟩
    · have raw := SpacingProfile.profile (u:=L) lo (by omega) g le_rfl (.inl rfl) _ coef
      have near : Width N L R≤7*(L:ℝ)/5+10 := by unfold Width; linarith only [edge]
      refine ⟨?_,by linarith only [near,leftL,nlo]⟩
      by_contra! h
      have hL := Nat.cast_nonneg (α:=ℝ) L
      have prod := mul_le_mul_of_nonneg_left near hL
      have high := mul_le_mul_of_nonneg_right h.le hL
      have rate := mul_le_mul_of_nonneg_right nlo hL
      nlinarith only [high,rate,prod,sq_nonneg (Width N L R-7*(L:ℝ)/5),
        h,nlo,near,raw,e,Nat.cast_nonneg (α:=ℝ) c]
  have left : 20*L≤3*N := by exact_mod_cast (show 20*(L:ℝ)≤3*N by linarith only [sharp.1])
  rw [width] at sharp
  have short : 4*(L+(N-R))≤N := by
    exact_mod_cast (show 4*((L+(N-R):ℕ):ℝ)≤N by linarith only [sharp.2])
  have gates : SourceSupply.Bounds N c L (N-R) := by
    apply EndpointSupply.of_profile lo cl.le left short
    have raw := SpacingProfile.profile (u:=c) (by omega) (by omega) g cl.le (.inr ⟨rfl,unit⟩) _ coef
    rw [Nat.cast_sub g.right_ground]
    dsimp only [Width,ShortSupplyProfile20258.alpha,ShortSupplyProfile20258.kappa] at raw e ⊢
    linarith only [raw,e,Nat.cast_nonneg (α:=ℝ) c,show (c:ℝ)≤L by exact_mod_cast cl.le]
  exact DirectRestore20258.actual_restore_with_supply g (by omega) (by omega)
    (SourceSupply.supply (by omega) g.root_left g.left_right g.right_ground gates) count (by omega) iv

theorem common_upper {N : ℕ} {F : Finset (Finset ℤ)} (lo : 9000≤N) (hi : N<10000)
    (legal : Legal (Ground N) F) (root : ∃ c∈Ground N, ∀ S∈Retained N 12 F, ¬IsAP S → c∈S) :
    F.card≤B N := by
  by_cases near : B N≤F.card
  · rcases EndpointStart.actual_initial_preparation (by omega) (by omega) legal near root with paid|start
    · exact paid
    obtain ⟨H,c,L,R,P,T,_,card,g⟩ := start
    exact card ▸ restore lo hi g
  · omega

#print axioms common_upper
end JSP233.EndpointWindow
