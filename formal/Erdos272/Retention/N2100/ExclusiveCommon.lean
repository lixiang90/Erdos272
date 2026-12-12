module

public import Erdos272.Retention.N2100.ExclusiveStart
public import Erdos272.Retention.N2100.ExclusiveProfile
public import Erdos272.Retention.N2100.ExclusiveAxes
public import Erdos272.Retention.N2100.ExclusiveSupply
public import Erdos272.Retention.N2300.ClippedRestore
public import Erdos272.Global.N19016.CompressedResult

@[expose] public section
namespace JSP233.ExclusiveWindow
open StarCompletion DenseDeletion40 RootModel291012 SourceBridge208 NearAP36
set_option autoImplicit false

/-- High density pays for the omitted sets. Two projected inequalities then
supply the row matching and the last recovery step. -/
private theorem restore {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 2100≤N) (hi : N<2300) (g : Start N c L R F P T) : F.card≤B N := by
  classical
  obtain ⟨amount,left,short,count,unit,density⟩ := ExclusiveAxes.actual lo hi g
  have iv := RootIntervals20258.actual_intervals g unit
  have omitted : Omitted N c F⊆F := (Finset.filter_subset _ _).trans (actual_deleted_subset N 12 F)
  have law : Legal (Ground N) (Omitted N c F) := ⟨fun S hs => g.legal.1 S (omitted hs),
    fun S hs T ht => g.legal.2 S (omitted hs) T (omitted ht)⟩
  have except := exceptional (k:=(29*N+49)/50) lo (by omega) (by omega) law
    (fun S hs => by have := density S (omitted hs) (Finset.mem_filter.mp hs).2; omega)
  have rn := g.right_ground
  have cl := g.root_left
  obtain ⟨gap,reach⟩ := ExclusiveSupply.of_profile (b:=N-R) lo cl.le (by
    rw [Nat.cast_sub rn]
    dsimp only [ExclusiveProfile.Gates,Width] at amount
    have e : 8*((Omitted N c F).card:ℝ)≤7*N := by exact_mod_cast count
    have save := mul_nonneg (Nat.cast_nonneg (α:=ℝ) L)
      (sub_nonneg.mpr (show (c:ℝ)≤L by exact_mod_cast cl.le))
    linarith only [amount,e,save,Nat.cast_nonneg (α:=ℝ) L,Nat.cast_nonneg (α:=ℝ) c,Nat.cast_nonneg (α:=ℝ) N])
  let J := (Omitted N c F).filter fun S => (29*N+49)/50≤MaxAPSize S
  have part : J.card+((Omitted N c F).filter fun S => ¬(29*N+49)/50≤MaxAPSize S).card =
      (Omitted N c F).card := Finset.card_filter_add_card_filter_not (s:=Omitted N c F) _
  refine ClippedRestore.restore g (by omega) (by omega) ⟨left,short,gap,by omega,reach⟩
    J (Finset.filter_subset _ _) (by omega) (u:=(N:ℤ)/2) ?_ iv
  intro S hs
  obtain ⟨mem,long⟩ := Finset.mem_filter.mp hs
  have k := CoverWindow.centre (by omega) (by omega) (law.1 S mem) long
  exact ⟨Finset.mem_inter.mpr ⟨k (Finset.mem_Icc.mpr (by omega)),Finset.mem_Icc.mpr (by omega)⟩,
    Finset.mem_inter.mpr ⟨k (Finset.mem_Icc.mpr (by omega)),Finset.mem_Icc.mpr (by omega)⟩⟩

theorem common_upper {N : ℕ} {F : Finset (Finset ℤ)} (lo : 2100≤N) (hi : N<2300)
    (legal : Legal (Ground N) F) (root : ∃ c∈Ground N, ∀ S∈Retained N 12 F, ¬IsAP S → c∈S) :
    F.card≤B N := by
  by_cases near : B N≤F.card
  · rcases ExclusiveStart.actual_initial_preparation (by omega) (by omega) legal near root with paid|start
    · exact paid
    obtain ⟨H,c,L,R,P,T,_,card,g⟩ := start
    exact card ▸ restore lo hi g
  · omega

#print axioms common_upper
end JSP233.ExclusiveWindow
