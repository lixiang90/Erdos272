module

public import Erdos272.Retention.N12000.PowerStart

@[expose] public section
namespace JSP233.SourceStar
open StarCompletion StarResources30 CrossLine30 AffineLine30 StaircaseGeometry
open StaircaseSupply StaircaseTailBridge29 HarmonicAbel29 QuantitativeTail31
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

/-- Below extent 900 the dyadic harmonic bound at 1024 is stronger
than the linear majorant. The quadratic surplus already holds at 500. -/
private theorem surplus {C : Finset (ℕ × ℕ)}
    (valid : ∀p∈C,Valid p) (hl : 2≤Height C) (hr : 2≤Width C)
    (low : 500≤max (Height C) (Width C)) :
    ((Family C).card:ℝ)+((Family C).card:ℝ)/21≤(PrimitivePool (Family C)).card := by
  let M := max (Height C) (Width C)
  by_cases big : 900≤M
  · exact coordinates_pool_surplus_count_of_extent valid hl hr big
  have harm : Harmonic M≤753/100 :=
    (HarmonicSharp39.actual_harmonic_tight M 10 (by omega)).trans (by norm_num)
  have n : (500:ℝ)≤M := by exact_mod_cast low
  have nn := mul_le_mul_of_nonneg_right n (Nat.cast_nonneg (α:=ℝ) M)
  have hc : ((Family C).card:ℝ) ≤ ((M:ℝ)+1)^2 := by exact_mod_cast family_card_le_max_square C
  have paid := actual_defect_le_max_harmonic valid hl hr
  change ((Family C).card:ℝ)-(PrimitivePool (Family C)).card ≤
    -(107/1000:ℝ)*(M:ℝ)^2+3*M*Harmonic M+5*M+4 at paid
  nlinarith only [paid,hc,n,nn,mul_le_mul_of_nonneg_left harm (Nat.cast_nonneg (α:=ℝ) M)]

private theorem unit_surplus (F : Finset (Finset ℤ))
    (hF : ∀ S ∈ F, ∃ l r : ℕ, S = Window l r ∧ 4 ≤ S.card)
    (hleft : ∃ S ∈ F, (-2 : ℤ) ∈ S) (hright : ∃ S ∈ F, (2 : ℤ) ∈ S)
    (hcard : 250000 < F.card) :
    (F.card : ℝ)+(F.card : ℝ)/21 ≤ (PrimitivePool F).card := by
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
  have hM : 500 ≤ max (Height C) (Width C) :=
    family_count_forces_extent C 500 (by rw [hC]; exact hcard)
  simpa only [hC] using surplus hvalid hL hR hM

theorem affine_surplus (c d : ℤ) (hd : 0<d)
    (F : Finset (Finset ℤ))
    (hF : ∀ S∈F, ∃ l r : ℕ, S=mapSet c d (Window l r) ∧ 4≤S.card)
    (hleft : ∃ S∈F, c-2*d∈S) (hright : ∃ S∈F, c+2*d∈S)
    (hcard : 250000<F.card) :
    (F.card:ℝ)+(F.card:ℝ)/21≤(gcdStepPool c d F).card := by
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
    (by rw [←hAc]; exact hcard)

#print axioms affine_surplus
end
end JSP233.SourceStar
