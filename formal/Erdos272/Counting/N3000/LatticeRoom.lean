module

public import Erdos272.Retention.N3400.CoverHall
public import Erdos272.Counting.N4500.PrimitiveHeight

@[expose] public section
namespace JSP233.LatticeRoom
open StaircaseGeometry StaircaseSupply StaircaseTailBridge29 HarmonicAbel29 QuantitativeTail31
open CoverHall (pool)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

private theorem harmonic (i : ℕ) : Harmonic i≤223/50+(i:ℝ)/128 := by
  have a := RootHeight20258.harmonic_tangent i 128 (by decide)
  have b := HarmonicSharp39.actual_harmonic_tight 127 7 (by decide)
  norm_num only [Nat.reduceSub,Nat.cast_ofNat] at a b
  linarith only [a,b]

/-- Even charging the full rectangle of excluded pairs leaves a surplus.
First take h up to b/2, then complete the square in b. -/
private theorem rectangle {h m b : ℝ} (hb : 2*h≤b)
    (bm : b≤m) (big : 162≤m) :
    (b/2+1)*(m-b) ≤
      (299/1000)*h^2+(291/1000)*m^2-(401/1000)*h*m-(46/5)*(h+m)-4 := by
  have side := mul_nonneg (show 0≤b/2-h by linarith only [hb])
    (show 0≤401/1000*m+46/5-299/1000*(h+b/2) by linarith only [big,bm,hb])
  have sq := sq_nonneg (2299*b-1401*m-7200)
  have grow := mul_nonneg (sub_nonneg.mpr big) (show 0≤m by linarith only [big])
  ring_nf at side sq grow ⊢
  linarith only [side,sq,grow,big]

private theorem surplus {T : Finset (ℕ×ℕ)} {A B : ℕ}
    (a : 1≤A) (valid : ∀ p∈T, Valid p)
    (left : 2≤Height T) (large : 162≤Width T) (wide : B<Width T)
    (bill : 2*(A+Height T)≤B+2) :
    T.card+(A+Height T)*(Width T-B)≤(PrimitivePool (Family T)).card := by
  let h : ℝ := Height T
  let m : ℝ := Width T
  let b : ℝ := B
  have hp : 0≤h := Nat.cast_nonneg _
  have mp : 0≤m := Nat.cast_nonneg _
  have long : (162:ℝ)≤m := by dsimp [m]; exact_mod_cast large
  have bm : b≤m := by dsimp [b,m]; exact_mod_cast wide.le
  have small : 2*h≤b := by dsimp [h,b]; exact_mod_cast (show 2*Height T≤B by omega)
  have cost : ((A:ℝ)+h)≤b/2+1 := by
    have t : 2*((A:ℝ)+h)≤b+2 := by dsimp [h,b]; exact_mod_cast bill
    linarith only [t]
  have area := (mul_le_mul_of_nonneg_right cost (sub_nonneg.mpr bm)).trans (rectangle small bm long)
  have loss := actual_defect_le_harmonic valid left (by omega)
  rw [family_card] at loss
  unfold rationalQuadraticLoss at loss
  have bound : (T.card:ℝ)+((A:ℝ)+h)*(m-b)≤(PrimitivePool (Family T)).card := by
    dsimp only [h,m,b] at *
    nlinarith only [loss,area,hp,mp,mul_nonneg hp mp,
      mul_le_mul_of_nonneg_left (harmonic (Height T)) hp,
      mul_le_mul_of_nonneg_left (harmonic (Width T)) hp,
      mul_le_mul_of_nonneg_left (harmonic (Width T)) mp,
      sq_nonneg (Height T:ℝ),sq_nonneg (Width T:ℝ)]
  dsimp only [h,m,b] at bound
  rw [←Nat.cast_sub wide.le] at bound
  exact_mod_cast bound

/-- The discarded pair has one endpoint below A and the other above B.
Use these endpoints as a single ordered pair, independently of the
number of windows that contain it. -/
theorem enough {T : Finset (ℕ×ℕ)} {A B : ℕ}
    (a : 1≤A) (valid : ∀ p∈T, Valid p)
    (left : 2≤Height T) (large : 162≤Width T) (wide : B<Width T)
    (bill : 2*(A+Height T)≤B+2) : T.card≤(T.biUnion (pool A B)).card := by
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
  have pay := surplus a valid left large wide bill
  omega

#print axioms enough
end
end JSP233.LatticeRoom
