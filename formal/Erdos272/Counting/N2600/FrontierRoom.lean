module

public import Erdos272.Retention.N3400.CoverHall
public import Erdos272.Counting.N2600.FrontierSurplus

@[expose] public section
namespace JSP233.FrontierRoom
open StaircaseGeometry StaircaseSupply StaircaseTailBridge29 HarmonicAbel29 QuantitativeTail31
open CoverHall (pool)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false


/-- The entire rectangle of lost pairs fits into the surplus. -/
private theorem rectangle {h m b : ℝ} (hb : 15*h≤8*b) (bp : 0≤b)
    (bm : b≤m) (big : 72≤m) :
    (8*b/15+1)*(m-b) ≤
      (3039/10000)*h^2+(3029/10000)*m^2-(1961/5000)*h*m-(139/100)*h-(373/100)*m-4 := by
  have side := mul_nonneg (show 0≤8*b/15-h by linarith only [hb])
    (show 0≤1961/5000*m+139/100-3039/10000*(h+8*b/15) by linarith only [big,bm,hb])
  have sq := sq_nonneg (2*(619776/1000000)*b-(6961/5000)*(8/15)*m)
  have grow := mul_nonneg (sub_nonneg.mpr big) (show 0≤m by linarith only [big])
  ring_nf at side sq grow ⊢
  linarith only [side,sq,grow,big,bp]

private theorem surplus {T : Finset (ℕ×ℕ)} {A B : ℕ}
    (a : 1≤A) (valid : ∀ p∈T, Valid p)
    (left : 2≤Height T) (large : 72≤Width T) (wide : B<Width T) (top : Width T<5000)
    (bill : 15*(A+Height T)≤8*B+14) :
    T.card+(A+Height T)*(Width T-B)≤(PrimitivePool (Family T)).card := by
  let h : ℝ := Height T
  let m : ℝ := Width T
  let b : ℝ := B
  have long : (72:ℝ)≤m := by dsimp [m]; exact_mod_cast large
  have bm : b≤m := by dsimp [b,m]; exact_mod_cast wide.le
  have small : 15*h≤8*b := by dsimp [h,b]; exact_mod_cast (show 15*Height T≤8*B by omega)
  have cost : ((A:ℝ)+h)≤8*b/15+1 := by
    have t : 15*((A:ℝ)+h)≤8*b+14 := by dsimp [h,b]; exact_mod_cast bill
    linarith only [t]
  have area := (mul_le_mul_of_nonneg_right cost (sub_nonneg.mpr bm)).trans
    (rectangle small (Nat.cast_nonneg _) bm long)
  have loss := FrontierSurplus.actual valid left (by omega) (by omega) (by omega)
  dsimp only at loss
  rw [family_card] at loss
  have bound : (T.card:ℝ)+((A:ℝ)+h)*(m-b)≤(PrimitivePool (Family T)).card := by
    dsimp only [h,m,b] at *
    linarith only [loss,area]
  dsimp only [h,m,b] at bound
  rw [←Nat.cast_sub wide.le] at bound
  exact_mod_cast bound

/-- The discarded pair has one endpoint below A and the other above B.
Use these endpoints as a single ordered pair, independently of the
number of windows that contain it. -/
theorem enough {T : Finset (ℕ×ℕ)} {A B : ℕ}
    (a : 1≤A) (valid : ∀ p∈T, Valid p)
    (left : 2≤Height T) (large : 72≤Width T) (wide : B<Width T)
    (top : Width T<5000) (bill : 15*(A+Height T)≤8*B+14) : T.card≤(T.biUnion (pool A B)).card := by
  let U := Finset.Ico (-(Height T:ℤ)) (A:ℤ) ×ˢ Finset.Ioc (B:ℤ) (Width T:ℤ)
  let f := fun p : ℤ×ℤ => ({p.1,p.2} : Finset ℤ)
  have sub : PrimitivePool (Family T)⊆T.biUnion (pool A B)∪U.image f := by
    intro Q hQ
    obtain ⟨S,mem,h⟩ := Finset.mem_biUnion.mp hQ
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp mem
    by_cases good : (∀ x∈Q, x≤(B:ℤ)) ∨ (∀ x∈Q, (A:ℤ)≤x)
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨h,good⟩⟩)
    push Not at good
    obtain ⟨⟨y,hy,by'⟩,x,hx,xa⟩ := good
    obtain ⟨inside,card,_⟩ := (mem_primitiveBadPairs _ _).mp h
    have low := (mem_window _ _ _).mp (inside hx)
    have high := (mem_window _ _ _).mp (inside hy)
    have l : p.1≤Height T := Finset.le_sup (f:=Prod.fst) hp
    have r : p.2≤Width T := Finset.le_sup (f:=Prod.snd) hp
    have ne : x≠y := by omega
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x,y),?_,?_⟩)
    · exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨by dsimp; omega,xa⟩,
        Finset.mem_Ioc.mpr ⟨by',by dsimp; omega⟩⟩
    · apply Finset.eq_of_subset_of_card_le (show ({x,y}:Finset ℤ)⊆Q from Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
      simp [card,ne]
  have count := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have size : U.card=(A+Height T)*(Width T-B) := by
    dsimp only [U]
    rw [Finset.card_product,Int.card_Ico,Int.card_Ioc]
    congr 1 <;> omega
  have cap : (U.image f).card≤U.card := Finset.card_image_le
  have pay := surplus a valid left large wide top bill
  omega

#print axioms enough
end
end JSP233.FrontierRoom
