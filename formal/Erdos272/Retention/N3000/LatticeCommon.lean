module

public import Erdos272.Retention.N3000.LatticeStart
public import Erdos272.Retention.N3000.LatticeProfile
public import Erdos272.Retention.N3000.LatticeAxes
public import Erdos272.Retention.N3000.LatticeSupply
public import Erdos272.Retention.N3000.LatticeRestore
public import Erdos272.Global.N19016.CompressedResult

@[expose] public section
namespace JSP233.LatticeWindow
open StarCompletion DenseDeletion40 RootModel291012 SourceBridge208 NearAP36
set_option autoImplicit false

/-- High density pays for the omitted sets. Two projected inequalities then
supply the row matching and the last recovery step. -/
private theorem restore {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 3000≤N) (hi : N<3400) (g : Start N c L R F P T) : F.card≤B N := by
  classical
  obtain ⟨amount,left,short,count,unit,density⟩ := LatticeAxes.actual lo hi g
  have iv := RootIntervals20258.actual_intervals g unit
  have omitted : Omitted N c F⊆F := (Finset.filter_subset _ _).trans (actual_deleted_subset N 12 F)
  have law : Legal (Ground N) (Omitted N c F) := ⟨fun S hs => g.legal.1 S (omitted hs),
    fun S hs T ht => g.legal.2 S (omitted hs) T (omitted ht)⟩
  have except := exceptional (k:=(14*N+24)/25) lo (by omega) (by omega) law
    (fun S hs => by have := density S (omitted hs) (Finset.mem_filter.mp hs).2; constructor <;> omega)
  have rn := g.right_ground
  have cl := g.root_left
  obtain ⟨gap,reach⟩ := LatticeSupply.of_profile (b:=N-R) lo cl.le (by
    rw [Nat.cast_sub rn]
    unfold LatticeProfile.Gates at amount
    have e : 100*((Omitted N c F).card:ℝ)≤92*N := by exact_mod_cast count
    have hw : 0≤Width N L R := add_nonneg (Nat.cast_nonneg L)
      (sub_nonneg.mpr (by exact_mod_cast rn))
    linarith only [amount,e,hw,Nat.cast_nonneg (α:=ℝ) N])
  let J := (Omitted N c F).filter fun S => (14*N+24)/25≤MaxAPSize S
  have part : J.card+((Omitted N c F).filter fun S => ¬(14*N+24)/25≤MaxAPSize S).card =
      (Omitted N c F).card := Finset.card_filter_add_card_filter_not (s:=Omitted N c F) _
  refine LatticeRestore.restore g (by omega) (by omega) ⟨left,short,gap,by omega,reach⟩
    J (Finset.filter_subset _ _) (by omega) (u:=(N:ℤ)/2) ?_ iv
  intro S hs
  obtain ⟨mem,long⟩ := Finset.mem_filter.mp hs
  have k := CoverWindow.centre (by omega) (by omega) (law.1 S mem) long
  exact ⟨Finset.mem_inter.mpr ⟨k (Finset.mem_Icc.mpr (by omega)),Finset.mem_Icc.mpr (by omega)⟩,
    Finset.mem_inter.mpr ⟨k (Finset.mem_Icc.mpr (by omega)),Finset.mem_Icc.mpr (by omega)⟩⟩

theorem common_upper {N : ℕ} {F : Finset (Finset ℤ)} (lo : 3000≤N) (hi : N<3400)
    (legal : Legal (Ground N) F) (root : ∃ c∈Ground N, ∀ S∈Retained N 12 F, ¬IsAP S → c∈S) :
    F.card≤B N := by
  by_cases near : B N≤F.card
  · rcases LatticeStart.actual_initial_preparation (by omega) (by omega) legal near root with paid|start
    · exact paid
    obtain ⟨H,c,L,R,P,T,_,card,g⟩ := start
    exact card ▸ restore lo hi g
  · omega

#print axioms common_upper
end JSP233.LatticeWindow
