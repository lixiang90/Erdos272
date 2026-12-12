module

public import Erdos272.Retention.N4500.PrimitiveAxes
public import Erdos272.Counting.N94488.HalfTrace94488
public import Erdos272.Retention.LongTerminal35

@[expose] public section
namespace JSP233.PrimitiveReturn
open StarCompletion APGeometry ThinFringe33 RootModel291012 HalfTrace94488 LongTerminal35
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

/-- Dense traces on the common interval contain the same two neighbours. -/
theorem keys {N L R : ℕ} {F E : Finset (Finset ℤ)}
    (hL : 1 ≤ L) (hLR : L ≤ R) (hRN : R ≤ N)
    (hF : Legal (Ground N) F) (hEF : E ⊆ F) (hbad : ∀ S ∈ E, ¬IsAP S)
    (hcore : ∃ H ∈ F, IsAP H ∧ Finset.Icc (L : ℤ) (R : ℤ) ⊆ H)
    (hdense : ∀ S ∈ E, ((N : ℝ)+Width N L R)/2 < S.card) :
    ∃ u : ℤ, ∀ S∈E, u∈S∩Finset.Icc (L:ℤ) R ∧ u+1∈S∩Finset.Icc (L:ℤ) R := by
  obtain ⟨H, hHF, hHAP, hIH⟩ := hcore
  have hout := ground_interval_exterior_card N (L := (L : ℤ)) (R := (R : ℤ))
    (by exact_mod_cast hL) (by exact_mod_cast hLR) (by exact_mod_cast hRN)
  have houtR : ((Ground N\Finset.Icc (L : ℤ) (R : ℤ)).card : ℝ) =
      (L : ℝ)+N-R-1 := by
    have hh : ((Ground N\Finset.Icc (L : ℤ) (R : ℤ)).card : ℝ) =
        (N : ℝ)-((R : ℝ)-L+1) := by exact_mod_cast hout
    linarith only [hh]
  have hgeom : ∀ S ∈ E,
      APAt 1 (Centre (L : ℤ) R) (S∩Finset.Icc (L : ℤ) (R : ℤ)) ∧
      Centre (L : ℤ) R ∈ S∩Finset.Icc (L : ℤ) (R : ℤ) ∧
      Centre (L : ℤ) R+1 ∈ S∩Finset.Icc (L : ℤ) (R : ℤ) := by
    intro S hS
    have hSH : S ≠ H := by intro he; exact hbad S hS (he.symm ▸ hHAP)
    obtain ⟨d, p, hp⟩ := apAt_interval_trace (hF.2 S (hEF hS) H hHF hSH) hIH
    have hc := card_le_trace_add_exterior (K := Finset.Icc (L : ℤ) (R : ℤ)) (hF.1 S (hEF hS))
    have hcR : (S.card : ℝ) ≤ (S∩Finset.Icc (L : ℤ) (R : ℤ)).card+
        (Ground N\Finset.Icc (L : ℤ) (R : ℤ)).card := by exact_mod_cast hc
    have hd := hdense S hS
    dsimp only [Width] at hd
    have hcardR : (R : ℝ)-L+2 < 2*((S∩Finset.Icc (L : ℤ) (R : ℤ)).card : ℝ) := by
      linarith only [hcR, houtR, hd]
    have hcard : (R : ℤ)-L+2 < 2*((S∩Finset.Icc (L : ℤ) (R : ℤ)).card : ℤ) := by
      exact_mod_cast hcardR
    have hne : (S∩Finset.Icc (L : ℤ) (R : ℤ)).Nonempty := by
      apply Finset.card_pos.mp
      have hLRZ : (L : ℤ) ≤ R := by exact_mod_cast hLR
      omega
    have hAP : IsAP (S∩Finset.Icc (L : ℤ) (R : ℤ)) :=
      by
        obtain ⟨x, hx⟩ := hne
        exact (isAP_iff_exists_APAt _).mpr ⟨d, x, apAt_rebase hp hx, hx⟩
    exact large_trace_central (by exact_mod_cast hLR) (Finset.inter_subset_right) hAP hcard
  exact ⟨Centre (L:ℤ) R,fun S hs => (hgeom S hs).2⟩

def hull (I : Finset (ℕ×ℕ)) := I.biUnion Interval

/-- All the intervals and the omitted members share an adjacent pair.
A crooked member then has a private point outside every interval. -/
theorem outside {N c L R : ℕ} {F E : Finset (Finset ℤ)} {u : ℤ}
    (law : Legal (Ground N) F) (sub : E⊆F) (bad : ∀ S∈E, ¬IsAP S)
    (key : ∀ S∈E, u∈S∩Finset.Icc (L:ℤ) R ∧ u+1∈S∩Finset.Icc (L:ℤ) R)
    (I : Finset (ℕ×ℕ)) (hv : ValidIntervals N c L R I) (hne : I.Nonempty)
    (inc : Intervals I⊆F) : E.card+(hull I).card≤N := by
  let A := E∪Intervals I
  have entire : A⊆F := Finset.union_subset sub inc
  obtain ⟨p,hp⟩ := hne
  have covered : Interval p∈A := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p,hp,rfl⟩)
  have proper {S T} (hs : S∈E) (ht : T∈Intervals I) : S≠T := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ht
    intro eq
    have point := Finset.mem_Icc.mp (show u∈Interval q by rw [←eq]; exact (Finset.mem_inter.mp (key S hs).1).1)
    apply bad S hs
    rw [eq]
    exact UnitPrivate32.icc_isAP _ _ (by omega)
  have unique (S) (hs : S∈E) : ∃ x∈S, ∀ T∈A,T≠S → x∉T := by
    obtain ⟨a,b⟩ := key S hs
    have pair (T) (ht : T∈A) (ne : T≠S) :
        PrivateUnion.APAt 1 u (fun x => x∈S ∧ x∈T) ∧ u∈T := by
      have points : u∈T ∧ u+1∈T := by
        rcases Finset.mem_union.mp ht with ht|ht
        · exact ⟨(Finset.mem_inter.mp (key T ht).1).1,(Finset.mem_inter.mp (key T ht).2).1⟩
        obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ht
        obtain ⟨_,l,r,_⟩ := hv q hq
        have s := Finset.mem_Icc.mp (Finset.mem_inter.mp a).2
        have t := Finset.mem_Icc.mp (Finset.mem_inter.mp b).2
        simp only [Interval,Finset.mem_Icc]
        omega
      have ap := (isAP_predicate_iff _).mpr (law.2 S (sub hs) T (entire ht) ne.symm)
      simp only [Finset.mem_inter] at ap
      refine ⟨PrivateUnion.IsAP_same_step_of_adjacent 1 u (fun x => x∈S) _ (by decide) ap
        ⟨(Finset.mem_inter.mp a).1,points.1⟩ ⟨(Finset.mem_inter.mp b).1,points.2⟩
        (fun _ h => h.1) (by intros; omega),points.1⟩
    let others : List (ℤ→Prop) := (A.erase S).toList.map (fun T x => x∈T)
    have first := pair _ covered (proper hs (Finset.mem_image.mpr ⟨p,hp,rfl⟩)).symm
    obtain ⟨x,hx,_,alone⟩ := PrivateUnion.private_outside_core 1 u (fun x => x∈S)
      (fun x => x∈Interval p) others (fun h => bad S hs ((isAP_predicate_iff S).mp h))
      ⟨(Finset.mem_inter.mp a).1,first.2⟩ first.1 (by
        intro T ht
        obtain ⟨U,hu,rfl⟩ := List.mem_map.mp ht
        obtain ⟨ne,inA⟩ := Finset.mem_erase.mp (Finset.mem_toList.mp hu)
        exact pair U inA ne)
    refine ⟨x,hx,?_⟩
    intro T ht ne
    exact alone (fun z => z∈T) (List.mem_map.mpr
      ⟨T,Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨ne,ht⟩),rfl⟩)
  choose f hf using unique
  have ground : hull I⊆Ground N := by
    intro x hx
    obtain ⟨q,hq,k⟩ := Finset.mem_biUnion.mp hx
    exact law.1 _ (inc (Finset.mem_image.mpr ⟨q,hq,rfl⟩)) k
  have free (S) (hs : S∈E) : f S hs∈Ground N\hull I := by
    apply Finset.mem_sdiff.mpr
    refine ⟨law.1 _ (sub hs) (hf S hs).1,?_⟩
    intro hit
    obtain ⟨q,hq,k⟩ := Finset.mem_biUnion.mp hit
    have here : Interval q∈Intervals I := Finset.mem_image.mpr ⟨q,hq,rfl⟩
    exact (hf S hs).2 _ (Finset.mem_union_right _ here) (proper hs here).symm k
  have enough : E.card≤(Ground N\hull I).card := by
    apply Finset.card_le_card_of_injective (f:=fun S : E =>
      (⟨f S.val S.property,free S.val S.property⟩ : ↥(Ground N\hull I)))
    intro S T eq
    apply Subtype.ext
    by_contra ne
    apply (hf S.val S.property).2 T.val (Finset.mem_union_left _ T.property) (Ne.symm ne)
    rw [show f S.val S.property=f T.val T.property from congrArg (fun v => v.val) eq]
    exact (hf T.val T.property).1
  exact (Nat.add_le_add_right enough _).trans_eq
    ((Finset.card_sdiff_add_card_eq_card ground).trans (ground_card N))

#print axioms outside
end
end JSP233.PrimitiveReturn
