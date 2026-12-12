module

public import Erdos272.Counting.N2300.ClippedDemand
public import Erdos272.Retention.N2600.FrontierHall

@[expose] public section
namespace JSP233.ClippedHall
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

private theorem rows (A B M : ℕ) (hB : 6≤B) (bm : B≤M) :
    ClippedLoss.phi M ≤ ClippedLoss.phi B+
      ((Finset.Ioc B M).biUnion (PositiveRowPool A)).card+(M-B)*(A-1) := by
  rw [Finset.card_biUnion (by
    intro r _ s _ h
    exact positive_row_pools_disjoint A r s h)]
  have cost := Finset.sum_le_sum (s:=Finset.Ioc B M) (fun r hr => positive_count A
    (by have := Finset.mem_Ioc.mp hr; omega : 2≤r))
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Nat.card_Ioc] at cost
  simp only [positive_row_pool_card,ClippedLoss.phi]
  have shape (n : ℕ) : Finset.Icc 1 n = Finset.Ioc 0 n := by
    ext i; simp only [Finset.mem_Icc,Finset.mem_Ioc];omega
  rw [shape M, shape B,←Finset.sum_Ioc_consecutive Nat.totient (Nat.zero_le B) bm]
  omega

/-- Clip the windows at B. Their primitive pairs are disjoint from
the positive rows strictly beyond B supplied by a longest window. -/
theorem joint_hall_from_short_bound (C : Finset (ℕ×ℕ)) (A B H ε : ℕ)
    (hA : 2≤A) (hB : 6≤B)
    (valid : ∀ p∈C, Valid p)
    (hshort : ∀ S⊆C,
      S.card≤(S.biUnion (fun p => PrimitiveBadPairs (Window p.1 p.2))).card+ε)
    (hleft : ∀ p∈C, p.1≤H)
    (hright : ∀ p∈C, p.2<5000) (space : 6*(A-1)≤B) (bill : 3*(A+H-1)<2*B) :
    ∀ T⊆C, T.card≤(T.biUnion (pool A B)).card+ε := by
  have pos : 1≤A := by omega
  intro T hTC
  by_cases ne : T.Nonempty
  case neg => rw [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.card_empty]; exact Nat.zero_le _
  obtain ⟨p,hp,large⟩ := Finset.exists_max_image T Prod.snd ne
  have left : Height T≤H := Finset.sup_le (fun q hq => hleft q (hTC hq))
  have right : Width T=p.2 :=
    le_antisymm (Finset.sup_le (fun q hq => large q hq)) (Finset.le_sup (f:=Prod.snd) hp)
  by_cases thin : Height T≤1
  · exact CoverHall.joint_hall_from_short_bound T A B 1 ε pos hB
      (fun S hs => hshort S (hs.trans hTC))
      (fun q hq => (Finset.le_sup (f:=Prod.fst) hq).trans thin)
      (fun q hq => hright q (hTC hq)) (by omega) T (Finset.Subset.refl _)
  by_cases fit : p.2≤B
  · apply (hshort T hTC).trans
    apply Nat.add_le_add_right
    apply Finset.card_le_card
    intro Q hQ
    obtain ⟨q,hq,h⟩ := Finset.mem_biUnion.mp hQ
    exact Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_filter.mpr ⟨h,.inl (by
      intro x hx
      have m := (mem_window _ _ _).mp (((mem_primitiveBadPairs _ _).mp h).1 hx)
      exact m.2.trans (by exact_mod_cast (large q hq).trans fit))⟩⟩
  have top := hright p (hTC hp)
  let clip := fun q : ℕ×ℕ => (q.1,min q.2 B)
  let S := T.image clip
  let U := T.filter (fun q => ¬q.2≤B)
  let D := Finset.Ioc B p.2
  let X := PrimitivePool (Family S)
  let Y := D.biUnion (PositiveRowPool A)
  have hs : Height S=Height T := by
    apply le_antisymm
    · apply Finset.sup_le
      intro q hq
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hq
      change r.1≤Height T
      exact Finset.le_sup (f:=Prod.fst) hr
    · apply Finset.sup_le
      intro r hr
      change (clip r).1≤Height S
      exact Finset.le_sup (f:=Prod.fst) (Finset.mem_image.mpr ⟨r,hr,rfl⟩ : clip r∈S)
  have ws : Width S=B := by
    apply le_antisymm
    · apply Finset.sup_le
      intro q hq
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hq
      exact min_le_right _ _
    · have hx : clip p∈S := Finset.mem_image.mpr ⟨p,hp,rfl⟩
      exact le_trans (by simp [clip,(le_of_not_ge fit : B≤p.2)] : B≤(clip p).2) (Finset.le_sup (f:=Prod.snd) hx)
  have good (q) (hq : q∈S) : Valid q := by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hq
    have hv := valid r (hTC hr)
    unfold Valid at hv ⊢
    dsimp [clip]; omega
  have calcS := ClippedDemand.rectangle good (by omega) (by omega)
  rw [ws,hs] at calcS
  have calcY := rows A B p.2 hB (by omega)
  have total := ClippedLoss.room (h:=Height T) (by omega) hA hB
    (by omega : B≤p.2) (by omega) (by omega)
  have small : (T.filter (fun q => q.2≤B)).card≤S.card := by
    apply Finset.card_le_card
    intro q hq
    obtain ⟨mem,b⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_image.mpr ⟨q,mem,by simp [clip,b]⟩
  have hu : U.card≤(Height T+1)*(p.2-B) := by
    have sub : U⊆(Finset.range (Height T+1)) ×ˢ D := by
      intro q hq
      obtain ⟨qt,qy⟩ := Finset.mem_filter.mp hq
      have l : q.1≤Height T := Finset.le_sup (f:=Prod.fst) qt
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_Ioc.mpr ⟨lt_of_not_ge qy,large q qt⟩⟩
    have card := Finset.card_le_card sub
    rwa [Finset.card_product,Finset.card_range,show D.card=p.2-B from Nat.card_Ioc _ _] at card
  have count : (T.filter (fun q => q.2≤B)).card+U.card=T.card :=
    Finset.card_filter_add_card_filter_not (s:=T) (fun q => q.2≤B)
  have main : T.card≤X.card+Y.card := by
    rw [show A+Height T-1=A-1+Height T by omega,Nat.add_mul,Nat.mul_comm (A-1)] at total
    rw [Nat.add_mul,Nat.one_mul] at hu
    dsimp only [X,Y,D]
    omega
  have low (Q) (hQ : Q∈X) : Q∈T.biUnion (pool A B) ∧ ∀ x∈Q, x≤(B:ℤ) := by
    obtain ⟨W,hW,u⟩ := Finset.mem_biUnion.mp hQ
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hW
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hq
    have m := (mem_primitiveBadPairs _ _).mp u
    have z (x) (hx : x∈Q) := (mem_window _ _ _).mp (m.1 hx)
    have b (x) (hx : x∈Q) : x≤(B:ℤ) :=
      (z x hx).2.trans (by exact_mod_cast (min_le_right r.2 B))
    refine ⟨Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_filter.mpr ⟨?_,.inl b⟩⟩,b⟩
    refine (mem_primitiveBadPairs _ _).mpr ⟨?_,m.2⟩
    intro x hx
    exact (mem_window _ _ _).mpr ⟨(z x hx).1,(z x hx).2.trans (by exact_mod_cast (min_le_left r.2 B))⟩
  have high (Q) (hQ : Q∈Y) : Q∈T.biUnion (pool A B) ∧ ∃ x∈Q, (B:ℤ)<x := by
    obtain ⟨r,hr,h⟩ := Finset.mem_biUnion.mp hQ
    obtain ⟨l,u⟩ := Finset.mem_Ioc.mp hr
    obtain ⟨sub,pr,mem,b,_⟩ := positive_row_pool_geometry A p.1 r pos (by omega) Q h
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
  exact main.trans (card.trans (Nat.le_add_right _ _))

private theorem joint_geometry (A B : ℕ) (p : ℕ×ℕ) (Q : Finset ℤ) (hQ : Q∈pool A B p) :
    Q⊆Window p.1 p.2 ∧ IsPrimitiveBadPair Q ∧
      ((∀ x∈Q, x≤(B:ℤ)) ∨ (∀ x∈Q, (A:ℤ)≤x)) := by
  obtain ⟨h,b⟩ := Finset.mem_filter.mp hQ
  obtain ⟨u,v⟩ := (mem_primitiveBadPairs _ _).mp h
  exact ⟨u,v,b⟩

theorem joint_matching_with_dummy_geometry (C : Finset (ℕ×ℕ)) (A B H : ℕ)
    (hA : 2≤A) (hB : 6≤B)
    (hvalid : ∀ p∈C, 3≤p.1+p.2) (hleft : ∀ p∈C, p.1≤H)
    (hright : ∀ p∈C, p.2<5000) (space : 6*(A-1)≤B) (bill : 3*(A+H-1)<2*B) :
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
end JSP233.ClippedHall
