module

public import Erdos272.Arithmetic.N2600.FrontierRows
public import Erdos272.Counting.N2600.FrontierRoom

@[expose] public section
namespace JSP233.FrontierHall
open StarCompletion StaircaseGeometry AffineLine30 CrossLine30 StepHall33 ThinCore36 RowSupply
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

open CoverHall (pool)

private theorem positive_count {r : ℕ} (A : ℕ) (hr : 2≤r) :
    Nat.totient r≤(RowResidues A r).card+(A-1) := by
  let all := (Finset.range r).filter (fun a => Nat.Coprime r a)
  have sub : all⊆RowResidues A r∪Finset.Ico 1 A := by
    intro a ha
    obtain ⟨har,cop⟩ := Finset.mem_filter.mp ha
    by_cases h : A≤a
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨har,h,cop⟩)
    have : 0<a := by
      by_contra! le
      rw [show a=0 by omega] at cop
      simp at cop
      omega
    exact Finset.mem_union_right _ (Finset.mem_Ico.mpr (by omega))
  have hh := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  simpa only [all,Nat.totient_eq_card_coprime,Nat.card_Ico] using hh

private theorem room (A H y M : ℕ) (pos : 1≤A) (lo : 2≤y)
    (pay : (M-y)*(A+H) ≤ ∑ i∈Finset.Ioc y M, Nat.totient i) :
    (H+1)*(M-y) ≤ ((Finset.Ioc y M).biUnion (PositiveRowPool A)).card := by
  rw [Finset.card_biUnion (by
    intro r _ s _ h
    exact positive_row_pools_disjoint A r s h)]
  have cost := Finset.sum_le_sum (s:=Finset.Ioc y M) (fun r hr => positive_count A (by have := Finset.mem_Ioc.mp hr; omega : 2≤r))
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Nat.card_Ioc] at cost
  simp only [positive_row_pool_card]
  rw [show A+H=A-1+(H+1) by omega,Nat.mul_add,Nat.mul_comm _ (H+1)] at pay
  omega

/-- For each subfamily a single member reaching furthest to the right
supplies all the positive rows above the cut. Below it we use the ordinary
primitive pair matching. The two sets of witnesses are disjoint. -/
theorem joint_hall_from_short_bound (C : Finset (ℕ×ℕ)) (A B H ε : ℕ)
    (hA : 1≤A) (hB : 6≤B)
    (valid : ∀ p∈C, Valid p)
    (hshort : ∀ S⊆C,
      S.card≤(S.biUnion (fun p => PrimitiveBadPairs (Window p.1 p.2))).card+ε)
    (hleft : ∀ p∈C, p.1≤H)
    (hright : ∀ p∈C, p.2<5000) (space : 6*(A-1)≤B) (bill : 15*(A+H)≤8*B+14) :
    ∀ T⊆C, T.card≤(T.biUnion (pool A B)).card+ε := by
  intro T hTC
  by_cases ne : T.Nonempty
  case neg => rw [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.card_empty]; exact Nat.zero_le _
  obtain ⟨p,hp,large⟩ := Finset.exists_max_image T Prod.snd ne
  have left : Height T≤H := Finset.sup_le (fun q hq => hleft q (hTC hq))
  have right : Width T=p.2 :=
    le_antisymm (Finset.sup_le (fun q hq => large q hq)) (Finset.le_sup (f:=Prod.snd) hp)
  by_cases thin : Height T≤1
  · exact CoverHall.joint_hall_from_short_bound T A B 1 ε hA hB
      (fun S hs => hshort S (hs.trans hTC))
      (fun q hq => (Finset.le_sup (f:=Prod.fst) hq).trans thin)
      (fun q hq => hright q (hTC hq)) (by omega) T (Finset.Subset.refl _)
  have top := hright p (hTC hp)
  by_cases tall : 72≤p.2 ∧ B<p.2
  · exact (FrontierRoom.enough hA (fun q hq => valid q (hTC hq)) (by omega)
      (by omega) (by omega) (by omega) (by omega)).trans (Nat.le_add_right _ _)
  obtain ⟨y,yl,yb,pay⟩ := FrontierRows.suffix hB (by omega : p.2<72 ∨ p.2≤B) bill
  let S := T.filter (fun q => q.2≤y)
  let U := T.filter (fun q => ¬q.2≤y)
  let D := Finset.Ioc y p.2
  let X := S.biUnion (fun q => PrimitiveBadPairs (Window q.1 q.2))
  let Y := D.biUnion (PositiveRowPool A)
  have hs : S.card≤X.card+ε := hshort S ((Finset.filter_subset _ _).trans hTC)
  have hu : U.card≤Y.card := by
    have sub : U⊆(Finset.range (H+1)) ×ˢ D := by
      intro q hq
      obtain ⟨qt,qy⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hleft q (hTC qt))),
        Finset.mem_Ioc.mpr ⟨lt_of_not_ge qy,large q qt⟩⟩
    have card := Finset.card_le_card sub
    rw [Finset.card_product,Finset.card_range,show D.card=p.2-y from Nat.card_Ioc _ _] at card
    exact card.trans (room A H y p.2 hA yl pay)
  have low (Q) (hQ : Q∈X) : Q∈T.biUnion (pool A B) ∧ ∀ x∈Q, x≤(y:ℤ) := by
    obtain ⟨q,hq,h⟩ := Finset.mem_biUnion.mp hQ
    obtain ⟨qt,qy⟩ := Finset.mem_filter.mp hq
    have b (x) (hx : x∈Q) : x≤(y:ℤ) :=
      (Finset.mem_Icc.mp (((mem_primitiveBadPairs _ _).mp h).1 hx)).2.trans (by exact_mod_cast qy)
    exact ⟨Finset.mem_biUnion.mpr ⟨q,qt,Finset.mem_filter.mpr ⟨h,
      .inl (fun x hx => (b x hx).trans (by exact_mod_cast yb))⟩⟩,b⟩
  have high (Q) (hQ : Q∈Y) : Q∈T.biUnion (pool A B) ∧ ∃ x∈Q, (y:ℤ)<x := by
    obtain ⟨r,hr,h⟩ := Finset.mem_biUnion.mp hQ
    obtain ⟨l,u⟩ := Finset.mem_Ioc.mp hr
    obtain ⟨sub,pr,mem,b,_⟩ := positive_row_pool_geometry A p.1 r hA (by omega) Q h
    refine ⟨Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨?_,.inr b⟩⟩,r,mem,by exact_mod_cast l⟩
    refine (mem_primitiveBadPairs _ _).mpr ⟨?_,pr⟩
    intro x hx
    obtain ⟨a,d⟩ := Finset.mem_Icc.mp (sub hx)
    exact Finset.mem_Icc.mpr ⟨a,d.trans (by exact_mod_cast u)⟩
  have dis : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro Q hX hY
    obtain ⟨x,hx,h⟩ := (high Q hY).2
    exact h.not_ge ((low Q hX).2 x hx)
  have sub : X∪Y⊆T.biUnion (pool A B) :=
    Finset.union_subset (fun Q h => (low Q h).1) (fun Q h => (high Q h).1)
  have card := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis] at card
  have count : S.card+U.card=T.card :=
    Finset.card_filter_add_card_filter_not (s:=T) (fun q => q.2≤y)
  omega

private theorem joint_geometry (A B : ℕ) (p : ℕ×ℕ) (Q : Finset ℤ) (hQ : Q∈pool A B p) :
    Q⊆Window p.1 p.2 ∧ IsPrimitiveBadPair Q ∧
      ((∀ x∈Q, x≤(B:ℤ)) ∨ (∀ x∈Q, (A:ℤ)≤x)) := by
  obtain ⟨h,b⟩ := Finset.mem_filter.mp hQ
  obtain ⟨u,v⟩ := (mem_primitiveBadPairs _ _).mp h
  exact ⟨u,v,b⟩

theorem joint_matching_with_dummy_geometry (C : Finset (ℕ×ℕ)) (A B H : ℕ)
    (hA : 1≤A) (hB : 6≤B)
    (hvalid : ∀ p∈C, 3≤p.1+p.2) (hleft : ∀ p∈C, p.1≤H)
    (hright : ∀ p∈C, p.2<5000) (space : 6*(A-1)≤B) (bill : 15*(A+H)≤8*B+14) :
    ∃ f : C→Option (Finset ℤ), Function.Injective f ∧
      (∀ p, f p=none → 2≤H) ∧
      ∀ p, f p=none ∨ ∃ Q, f p=some Q ∧ Q⊆Window p.val.1 p.val.2 ∧
        IsPrimitiveBadPair Q ∧
          ((∀ x∈Q, x≤(B:ℤ)) ∨ (∀ x∈Q, (A:ℤ)≤x)) := by
  by_cases hH : H≤1
  · obtain ⟨f,hf,hm⟩ := hall_without_dummy C (pool A B)
      (by
        have hh := joint_hall_from_short_bound C A B H 0 hA hB hvalid (by
          intro S hSC
          simpa only [add_zero] using coordinate_subfamily_thin_hall S
            (fun p hp => hvalid p (hSC hp)) (fun p hp => (hleft p (hSC hp)).trans hH)) hleft hright space bill
        simpa only [add_zero] using hh)
    refine ⟨fun p => some (f p),(Option.some_injective _).comp hf,?_,?_⟩
    · intro p hn
      simp at hn
    · intro p
      have hg := joint_geometry A B p.val (f p) (hm p)
      exact Or.inr ⟨f p,rfl,hg.1,hg.2.1,hg.2.2⟩
  · obtain ⟨f,hf,hm⟩ := hall_with_dummy C (pool A B)
      (joint_hall_from_short_bound C A B H 1 hA hB hvalid
        (fun S hSC => coordinate_subfamily_hall S (fun p hp => hvalid p (hSC hp))) hleft hright space bill)
    refine ⟨f,hf,fun _ _ => by omega,?_⟩
    intro p
    rcases Finset.mem_insert.mp (hm p) with he | he
    · exact Or.inl he
    · obtain ⟨Q,hQ,he⟩ := Finset.mem_image.mp he
      exact Or.inr ⟨Q,he.symm,joint_geometry A B p.val Q hQ⟩

#print axioms joint_matching_with_dummy_geometry
end
end JSP233.FrontierHall
