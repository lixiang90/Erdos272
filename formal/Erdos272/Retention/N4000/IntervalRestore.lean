module

public import Erdos272.Retention.N4000.IntervalTerminal
public import Erdos272.Counting.N4500.PrimitiveBoundary
public import Erdos272.Retention.N20258.DirectRestore20258

@[expose] public section
namespace JSP233.IntervalRestore
open StarCompletion StarResources30 LongTerminal35 TerminalDeficit51
open PrimitiveReturn IntervalTerminal RootModel291012 DenseDeletion40
open scoped Classical
set_option autoImplicit false

/-- Charge boundary codes against the union and omitted members outside it. -/
private theorem weighted_interval_terminal (N c L R : ℕ) (H : Finset (Finset ℤ))
    (I : Finset (ℕ×ℕ)) (hN : N<10010) (hc : 1≤c) (hcL : c<L) (hLR : L≤R) (hRN : R≤N)
    (hthin : IntervalRatio.AtRoot N c L R)
    (hv : ValidIntervals N c L R I) (hne : I.Nonempty)
    (hlegal : Legal (Ground N) (H∪Intervals I)) (hroot : Rooted H (c:ℤ))
    (e : ℕ) (charge : e+(hull I).card≤N) :
    2*(H∪Intervals I).card+2*e≤2*N.choose 2+c+7 := by
  have hr := actual_root_large_with_reservation N c L R H I hN hc hcL hLR hRN hthin hv hlegal hroot
  have hs := PrimitiveReturn.boundary N c L R H I hc hLR hv hne hlegal hroot
  have hp := reserved_card_partition N c L R I hLR hv
  have hd : Disjoint H (Intervals I) := by
    apply Finset.disjoint_left.mpr
    intro S hS hI
    obtain ⟨p,hpI,rfl⟩ := Finset.mem_image.mp hI
    obtain ⟨hcp,_,_,_⟩ := hv p hpI
    have hh := hroot (Interval p) hS
    simp only [Interval,Finset.mem_Icc] at hh
    omega
  have hf : (H∪Intervals I).card=H.card+I.card := by
    rw [Finset.card_union_of_disjoint hd,intervals_card N c L R I hLR hv]
  have hcN : c≤N := by omega
  have hU : (PairUniverse (c:ℤ) (Ground N)).card=(N-1).choose 2 := by
    unfold PairUniverse
    rw [Finset.card_powersetCard,Finset.card_erase_of_mem ((mem_ground _ _).mpr ⟨by omega,by omega⟩),ground_card]
  have hchoose : N.choose 2=(N-1)+(N-1).choose 2 := by
    calc
      N.choose 2=((N-1)+1).choose (1+1) := by congr 1; omega
      _=(N-1).choose 1+(N-1).choose 2 := Nat.choose_succ_succ _ _
      _=(N-1)+(N-1).choose 2 := by simp
  rw [hU] at hr
  rw [hf,hchoose]
  have hdiv : (c-1)/2≤c-1 := Nat.div_le_self _ _
  omega

private theorem weighted_native_interval_terminal_at (N c L R : ℕ) (G : Finset (Finset ℤ))
    (_hNlo : 160≤N) (hN : N<10010) (hc : 1≤c) (hcL : c<L) (hLR : L≤R) (hRN : R≤N)
    (hrect : IntervalRatio.AtRoot N c L R) (hlegal : Legal (Ground N) G)
    (hne : (Avoiders G (c:ℤ)).Nonempty)
    (hi : ∀ S∈Avoiders G (c:ℤ), ∃ a b : ℕ,
      c<a ∧ a≤L ∧ R≤b ∧ b≤N ∧ S=Interval (a,b))
    (e : ℕ) (charge : ∀ I, ValidIntervals N c L R I → I.Nonempty →
      Intervals I=Avoiders G (c:ℤ) → e+(hull I).card≤N) : 2*G.card+2*e≤2*N.choose 2+c+7 := by
  have hthin := hrect
  obtain ⟨I,hv,hIA,hG⟩ := actual_avoider_interval_encoding N c L R G hi
  have hI : I.Nonempty := by
    obtain ⟨S,hS⟩ := hne
    rw [←hIA] at hS
    obtain ⟨p,hp,_⟩ := Finset.mem_image.mp hS
    exact ⟨p,hp⟩
  have hroot : Rooted (RootPart G (c:ℤ)) (c:ℤ) := fun S hS => (Finset.mem_filter.mp hS).2
  have hlegal' : Legal (Ground N) (RootPart G (c:ℤ)∪Intervals I) := hG ▸ hlegal
  rw [hG]
  exact weighted_interval_terminal N c L R (RootPart G (c:ℤ)) I hN hc hcL hLR hRN hthin hv hI hlegal' hroot e (charge I hv hI hIA)

theorem restore {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (g : Start N c L R F P T) (hN : 160 ≤ N) (hhi : N < 10010)
    (hs : IntervalRatio.AtRoot N c L R)
    (J : Finset (Finset ℤ)) (sub : J⊆Omitted N c F)
    (small : 30*((Omitted N c F).card-J.card)≤N)
    {u : ℤ} (key : ∀ S∈J, u∈S∩Finset.Icc (L:ℤ) R ∧ u+1∈S∩Finset.Icc (L:ℤ) R)
    (hi : ∀ S ∈ Avoiders (Retained N 12 F) (c : ℤ), ∃ a b : ℕ,
      c<a ∧ a≤L ∧ R≤b ∧ b≤N ∧ S=Interval (a,b)) : F.card ≤ B N := by
  let E := Omitted N c F
  let G := F \ E
  have hsub : E ⊆ F := (Finset.filter_subset _ _).trans (actual_deleted_subset N 12 F)
  have hGF : G ⊆ F := Finset.sdiff_subset
  have hLG : Legal (Ground N) G :=
    ⟨fun S hS => g.legal.1 S (hGF hS),fun S hS U hU => g.legal.2 S (hGF hS) U (hGF hU)⟩
  have he : Avoiders G (c : ℤ) = Avoiders (Retained N 12 F) (c : ℤ) :=
    actual_avoider_readdition N 12 F (c : ℤ)
  have hne : (Avoiders G (c : ℤ)).Nonempty := by
    rw [he]
    exact ⟨P,Finset.mem_filter.mpr ⟨g.right_member,g.right_avoids⟩⟩
  have hc : 1 ≤ c := by exact_mod_cast ((mem_ground N (c : ℤ)).mp g.root_mem).1
  have ht := weighted_native_interval_terminal_at N c L R G hN
    hhi hc g.root_left g.left_right g.right_ground hs hLG hne (he ▸ hi) J.card (by
      intro I hv nonempty eq
      apply PrimitiveReturn.outside g.legal (sub.trans hsub) _ key I hv nonempty
      · rw [eq]
        exact (Finset.filter_subset _ _).trans hGF
      · exact fun _ mem => (Finset.mem_filter.mp (Finset.mem_filter.mp (sub mem)).1).2.1)
  have part : G.card + (Omitted N c F).card = F.card := Finset.card_sdiff_add_card_eq_card hsub
  have := Finset.card_le_card sub
  have left := hs.left
  have := g.root_left
  unfold B
  omega

#print axioms restore
end JSP233.IntervalRestore
