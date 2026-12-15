module

public import Erdos272.Retention.N699.CenterStart
public import Erdos272.Retention.N699.CenterProfile
public import Erdos272.Counting.N712.GapCoreKernel
public import Erdos272.Retention.N699.CenterAxes
public import Erdos272.Retention.N699.CenterSupply
public import Erdos272.Retention.N724.FlankRestore
public import Erdos272.Global.N19016.CompressedResult

@[expose] public section
namespace JSP233.CenterWindow
open StarCompletion DenseDeletion40 RootModel291012 SourceBridge208 NearAP36
set_option autoImplicit false

/-- High density pays for the omitted sets. The projected inequality then
supplies the row matching and the last recovery step. -/
private theorem restore {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 699≤N) (hi : N<704) (g : Start N c L R F P T) : F.card≤B N := by
  classical
  obtain ⟨amount,unit,density⟩ := CenterAxes.actual lo hi g
  have iv := RootIntervals20258.actual_intervals g unit
  have omitted : Omitted N c F⊆F := (Finset.filter_subset _ _).trans (actual_deleted_subset N 12 F)
  have law : Legal (Ground N) (Omitted N c F) := ⟨fun S hs => g.legal.1 S (omitted hs),
    fun S hs T ht => g.legal.2 S (omitted hs) T (omitted ht)⟩
  have except := exceptional (k:=(543*N+999)/1000) lo (by omega) (by omega) law
    (fun S hs => by have := density S (omitted hs) (Finset.mem_filter.mp hs).2; omega)
  have count : ((Omitted N c F).card:ℝ)≤1*N := by
    have cap := dense_crooked (k:=(543*N+999)/1000) lo (by omega) (by omega) law (by omega)
      (fun S hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.1)
      (fun S hs => by have := density S (omitted hs) (Finset.mem_filter.mp hs).2; omega)
    rw [one_mul]
    exact_mod_cast (show (Omitted N c F).card≤N by omega)
  have rn := g.right_ground
  have cl := g.root_left
  have room : 1000*(c+(N-R))≤421*N := by
    obtain ⟨a,b,ca,_,_,_,eq⟩ := iv T (Finset.mem_filter.mpr ⟨g.left_member,g.left_avoids⟩)
    have inc : T⊆Finset.Icc ((c:ℤ)+1) (R:ℤ) := by
      intro x hx
      have up := g.left_upper x hx
      rw [eq] at hx
      have low := (Finset.mem_Icc.mp hx).1
      exact Finset.mem_Icc.mpr ⟨by omega,up⟩
    have card := Finset.card_le_card inc
    rw [Int.card_Icc] at card
    have big := density T (Finset.mem_sdiff.mp g.left_member).1 g.left_avoids
    omega
  obtain ⟨left,short,gap,reach⟩ := CenterSupply.of_profile lo (by have := (mem_ground N _).mp g.root_mem;omega) cl rn room count amount
  let J := (Omitted N c F).filter fun S => (543*N+999)/1000≤MaxAPSize S
  have part : J.card+((Omitted N c F).filter fun S => ¬(543*N+999)/1000≤MaxAPSize S).card =
      (Omitted N c F).card := Finset.card_filter_add_card_filter_not (s:=Omitted N c F) _
  refine FlankRestore.restore g (by omega) (by omega) ⟨left,short,gap,by omega,reach⟩
    J (Finset.filter_subset _ _) (by omega) (u:=(N:ℤ)/2) ?_ iv
  intro S hs
  obtain ⟨mem,long⟩ := Finset.mem_filter.mp hs
  have k := GapCoreWindow.centre (by omega) (by omega) (law.1 S mem) long
  exact ⟨Finset.mem_inter.mpr ⟨k (Finset.mem_Icc.mpr (by omega)),Finset.mem_Icc.mpr (by omega)⟩,
    Finset.mem_inter.mpr ⟨k (Finset.mem_Icc.mpr (by omega)),Finset.mem_Icc.mpr (by omega)⟩⟩

theorem common_upper {N : ℕ} {F : Finset (Finset ℤ)} (lo : 699≤N) (hi : N<704)
    (legal : Legal (Ground N) F) (root : ∃ c∈Ground N, ∀ S∈Retained N 12 F, ¬IsAP S → c∈S) :
    F.card≤B N := by
  by_cases near : B N≤F.card
  · rcases CenterStart.actual_initial_preparation (by omega) (by omega) legal near root with paid|start
    · exact paid
    obtain ⟨H,c,L,R,P,T,_,card,g⟩ := start
    exact card ▸ restore lo hi g
  · omega

#print axioms common_upper
end JSP233.CenterWindow
