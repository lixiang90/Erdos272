module

public import Erdos272.Counting.N4500.PrimitiveHeight

@[expose] public section
namespace JSP233.LatticeExtent
open StarCompletion StarResources30 CrossLine30 AffineLine30 StaircaseGeometry
open StaircaseSupply StaircaseTailBridge29 HarmonicAbel29 QuantitativeTail31
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

/-- Completing the square makes a single affine estimate valid at
every extent, without discarding small classes in full. -/
private theorem surplus {C : Finset (ℕ × ℕ)}
    (valid : ∀p∈C,Valid p) (hl : 2≤Height C) (hr : 2≤Width C) :
    ((Family C).card:ℝ)+(((Family C).card:ℝ)-11000)/10≤(PrimitivePool (Family C)).card := by
  let h : ℝ := Height C
  let w : ℝ := Width C
  have bound (m : ℕ) : Harmonic m≤32857/6400+(m:ℝ)/256 := by
    have a := RootHeight20258.harmonic_tangent m 256 (by decide)
    have b := HarmonicSharp39.actual_harmonic_tight 255 8 (by decide)
    norm_num only [Nat.reduceSub,Nat.cast_ofNat] at a b
    linarith only [a,b]
  have nh : 0≤h := Nat.cast_nonneg _
  have nw : 0≤w := Nat.cast_nonneg _
  have demand : ((Family C).card:ℝ)≤(h+1)*(w+1) := by
    dsimp only [h,w]
    exact_mod_cast family_card_le_rectangle C
  have loss := actual_defect_le_harmonic valid hl hr
  unfold rationalQuadraticLoss at loss
  have debt : ((Family C).card:ℝ)-(PrimitivePool (Family C)).card+((Family C).card:ℝ)/10 ≤
      5+(1031/100)*(h+w)-(49/1000)*(h^2+w^2) := by
    dsimp only [h,w] at *
    nlinarith only [loss,demand,sq_nonneg ((Height C:ℝ)-Width C),
      mul_le_mul_of_nonneg_left (bound (Height C)) nh,
      mul_le_mul_of_nonneg_left (bound (Width C)) nh,
      mul_le_mul_of_nonneg_left (bound (Width C)) nw,nh,nw,
      sq_nonneg (Height C:ℝ),sq_nonneg (Width C:ℝ)]
  nlinarith only [debt,sq_nonneg (h-5155/49),sq_nonneg (w-5155/49)]

private theorem unit_surplus (F : Finset (Finset ℤ))
    (hF : ∀ S ∈ F, ∃ l r : ℕ, S = Window l r ∧ 4 ≤ S.card)
    (hleft : ∃ S ∈ F, (-2 : ℤ) ∈ S) (hright : ∃ S ∈ F, (2 : ℤ) ∈ S) :
    (F.card : ℝ)+((F.card : ℝ)-11000)/10 ≤ (PrimitivePool F).card := by
  obtain ⟨C,hC,hvalid⟩ := exists_coordinates F hF
  have hL : 2 ≤ Height C := by
    obtain ⟨S,hS,hpoint⟩ := hleft
    have hSC : S ∈ Family C := by rw [hC]; exact hS
    obtain ⟨p,hp,heq⟩ := Finset.mem_image.mp hSC
    have hw : (-2 : ℤ) ∈ Window p.1 p.2 := by rw [heq]; exact hpoint
    have hm := (mem_window p.1 p.2 (-2)).mp hw
    have hh : p.1 ≤ Height C := Finset.le_sup (f := Prod.fst) hp
    omega
  have hR : 2 ≤ Width C := by
    obtain ⟨S,hS,hpoint⟩ := hright
    have hSC : S ∈ Family C := by rw [hC]; exact hS
    obtain ⟨p,hp,heq⟩ := Finset.mem_image.mp hSC
    have hw : (2 : ℤ) ∈ Window p.1 p.2 := by rw [heq]; exact hpoint
    have hm := (mem_window p.1 p.2 2).mp hw
    have hh : p.2 ≤ Width C := Finset.le_sup (f := Prod.snd) hp
    omega
  simpa only [hC] using surplus hvalid hL hR

theorem affine_surplus (c d : ℤ) (hd : 0<d)
    (F : Finset (Finset ℤ))
    (hF : ∀ S∈F, ∃ l r : ℕ, S=mapSet c d (Window l r) ∧ 4≤S.card)
    (hleft : ∃ S∈F, c-2*d∈S) (hright : ∃ S∈F, c+2*d∈S) :
    (F.card:ℝ)+((F.card:ℝ)-11000)/10≤(gcdStepPool c d F).card := by
  obtain ⟨U,hU,hunit⟩ := exists_normalized_family c d hd F (fun _ _ => True) (by
    intro S hS
    obtain ⟨l,r,heq,hlarge⟩ := hF S hS
    exact ⟨l,r,heq,hlarge,trivial⟩)
  have hUunit : ∀ T∈U, ∃ l r : ℕ, T=Window l r ∧ 4≤T.card := by
    intro T hT
    obtain ⟨l,r,heq,hlarge,htrue⟩ := hunit T hT
    exact ⟨l,r,heq,hlarge⟩
  have hUl : ∃ T∈U, (-2:ℤ)∈T := by
    obtain ⟨S,hS,hpoint⟩ := hleft
    have hSm : S∈mapFamily c d U := by rw [hU]; exact hS
    obtain ⟨T,hT,hmap⟩ := Finset.mem_image.mp hSm
    refine ⟨T,hT,(mem_mapSet c d hd T (-2)).mp ?_⟩
    rw [hmap]
    simpa [affine, sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc] using hpoint
  have hUr : ∃ T∈U, (2:ℤ)∈T := by
    obtain ⟨S,hS,hpoint⟩ := hright
    have hSm : S∈mapFamily c d U := by rw [hU]; exact hS
    obtain ⟨T,hT,hmap⟩ := Finset.mem_image.mp hSm
    refine ⟨T,hT,(mem_mapSet c d hd T 2).mp ?_⟩
    rw [hmap]
    simpa [affine, mul_comm] using hpoint
  have hAc : F.card=U.card := by rw [←hU,mapFamily_card c d hd]
  have hPc : (gcdStepPool c d F).card=(PrimitivePool U).card := by
    rw [←hU,gcdStepPool_mapFamily_card c d hd]
  rw [hAc,hPc]
  exact unit_surplus U hUunit hUl hUr

#print axioms affine_surplus
end
end JSP233.LatticeExtent
