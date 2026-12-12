module

public import Erdos272.Retention.N4000.IntervalExterior

@[expose] public section
namespace JSP233.CoverParity
open StarCompletion APGeometry APCount41 APExterior50
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

theorem rectangle {N L R d k : ℕ} {F : Finset (Finset ℤ)}
    (hF : Legal (Ground N) F) (hne : ∀ S∈F,S.Nonempty)
    (hstep : ∀ S∈F,∃ p:ℤ,APAt (d:ℤ) p S)
    (shift : ∀ S∈F, (k:ℤ)≤Low S) (hends : ∀ S∈F,Low S≤(L:ℤ) ∧ (R:ℤ)≤High S) :
    F.card≤((L-k)/d+1)*((N-R)/d+1) := by
  by_cases hf : F.Nonempty
  · obtain ⟨c,hc,hroot⟩ := actual_same_step_common_root hf hF hne hstep
    have hcN := (mem_ground N c).mp hc
    have hcc : (c.toNat:ℤ)=c := Int.toNat_of_nonneg (by omega)
    let X := {S // S∈F}
    let a (S:X) := (Low S.val).toNat
    let b (S:X) := (High S.val).toNat
    have haN : ∀ S:X,1≤Low S.val ∧ Low S.val≤N := fun S=>
      (mem_ground N _).mp (hF.1 S.val S.property (low_spec (hne S.val S.property)).1)
    have hbN : ∀ S:X,1≤High S.val ∧ High S.val≤N := fun S=>
      (mem_ground N _).mp (hF.1 S.val S.property (high_spec (hne S.val S.property)).1)
    have hac : ∀ S:X,(a S:ℤ)=Low S.val := fun S=>Int.toNat_of_nonneg (by have hh:=haN S;omega)
    have hbc : ∀ S:X,(b S:ℤ)=High S.val := fun S=>Int.toNat_of_nonneg (by have hh:=hbN S;omega)
    have hamod : ∀ S:X,Nat.ModEq d c.toNat (a S) := by
      intro S
      apply Nat.modEq_of_dvd
      rw [hac S,hcc]
      obtain ⟨p,hp⟩ := hstep S.val S.property
      exact apAt_dvd_sub hp (hroot S.val S.property) (low_spec (hne S.val S.property)).1
    have hbmod : ∀ S:X,Nat.ModEq d c.toNat (b S) := by
      intro S
      apply Nat.modEq_of_dvd
      rw [hbc S,hcc]
      obtain ⟨p,hp⟩ := hstep S.val S.property
      exact apAt_dvd_sub hp (hroot S.val S.property) (high_spec (hne S.val S.property)).1
    let A := (Finset.univ:Finset X).image a
    let B := (Finset.univ:Finset X).image b
    have hAcard : A.card≤(L-k)/d+1 := by
      apply actual_residue_interval_card (a:=c.toNat)
      · intro x hx
        obtain ⟨S,_,rfl⟩ := Finset.mem_image.mp hx
        have hlo := shift S.val S.property
        have hLo := (hends S.val S.property).1
        have hh := haN S
        have hc := hac S
        exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
      · intro x hx
        obtain ⟨S,_,rfl⟩ := Finset.mem_image.mp hx
        exact hamod S
    have hBcard : B.card≤(N-R)/d+1 := by
      apply actual_residue_interval_card (a:=c.toNat)
      · intro x hx
        obtain ⟨S,_,rfl⟩ := Finset.mem_image.mp hx
        have hHi := (hends S.val S.property).2
        have hh := hbN S
        have hc := hbc S
        exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
      · intro x hx
        obtain ⟨S,_,rfl⟩ := Finset.mem_image.mp hx
        exact hbmod S
    let f (S:X) := (a S,b S)
    have hinj : Function.Injective f := by
      intro S T he
      have ha : a S=a T := congrArg Prod.fst he
      have hb : b S=b T := congrArg Prod.snd he
      have hlo : Low S.val=Low T.val := by rw [←hac S,←hac T,ha]
      have hhi : High S.val=High T.val := by rw [←hbc S,←hbc T,hb]
      obtain ⟨p,hp⟩ := hstep S.val S.property
      obtain ⟨q,hq⟩ := hstep T.val T.property
      apply Subtype.ext
      exact same_step_equal_of_endpoints (hne S.val S.property) (hne T.val T.property) hp hq hlo hhi
    have hmaps : Set.MapsTo f (Finset.univ:Finset X) (A.product B) := by
      intro S _
      exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨S,Finset.mem_univ _,rfl⟩,
        Finset.mem_image.mpr ⟨S,Finset.mem_univ _,rfl⟩⟩
    have hh := Finset.card_le_card_of_injOn f hmaps hinj.injOn
    have hcount : F.card≤A.card*B.card := by
      simpa only [Finset.card_univ,Finset.product_eq_sprod,Finset.card_product,X,Fintype.card_coe] using hh
    exact hcount.trans (Nat.mul_le_mul hAcard hBcard)
  · have hz : F=∅ := Finset.not_nonempty_iff_eq_empty.mp hf
    simp only [hz,Finset.card_empty,Nat.zero_le]

theorem width {N L R d k : ℕ} {F : Finset (Finset ℤ)}
    (hRN : R ≤ N) (hF : Legal (Ground N) F)
    (hne : ∀ S ∈ F, S.Nonempty)
    (hstep : ∀ S ∈ F, ∃ p : ℤ, APAt (d : ℤ) p S)
    (kl : k≤L) (shift : ∀ S∈F, (k:ℤ)≤Low S)
    (hends : ∀ S ∈ F, Low S ≤ (L : ℤ) ∧ (R : ℤ) ≤ High S) :
    (F.card : ℝ) ≤ ((L : ℝ)-k) * (N - R) / (d : ℝ)^2 +
      ((L : ℝ) + (N - R)) / d + 1 := by
  have hr := rectangle hF hne hstep shift hends
  have hrR : (F.card : ℝ) ≤ (((L-k) / d : ℕ) + 1 : ℝ) *
      (((N - R) / d : ℕ) + 1 : ℝ) := by exact_mod_cast hr
  have hleft := Nat.cast_div_le (α := ℝ) (m := L-k) (n := d)
  rw [Nat.cast_sub kl] at hleft
  have hright := Nat.cast_div_le (α := ℝ) (m := N - R) (n := d)
  rw [Nat.cast_sub hRN] at hright
  have hp : (F.card : ℝ) ≤ (((L-k:ℕ):ℝ) / d + 1) * (((N : ℝ) - R) / d + 1) :=
    hrR.trans (mul_le_mul (by rw [Nat.cast_sub kl]; linarith only [hleft]) (by linarith only [hright])
      (by positivity) (by positivity))
  calc
    _ ≤ _ := hp
    _ ≤ _ := by
      rw [Nat.cast_sub kl]
      have t := div_nonneg (Nat.cast_nonneg (α:=ℝ) k) (Nat.cast_nonneg (α:=ℝ) d)
      rw [div_eq_mul_inv] at t
      simp only [div_eq_mul_inv,←inv_pow]
      linarith only [t]

def Four (F : Finset (Finset ℤ)) (c : ℕ) : Prop :=
  ∃ T∈F, IsAP T ∧ Step T=4 ∧ (c:ℤ)∈T

/-- A progression of step four through the root fixes the parity of all
progressions of step two, since each must intersect it. -/
theorem aligned {F : Finset (Finset ℤ)} {S : Finset ℤ} {N c : ℕ}
    (law : Legal (Ground N) F) (through : Four F c) (mem : S∈F) (ap : IsAP S)
    (step : Step S=2) (miss : (c:ℤ)∉S) (edge : (c:ℤ)≤High S) : (c:ℤ)≤Low S := by
  obtain ⟨T,ht,atT,d4,ct⟩ := through
  have ne : S≠T := by rintro rfl; contradiction
  obtain ⟨x,hx⟩ := isAP_nonempty (law.2 S mem T ht ne)
  obtain ⟨m,n⟩ := Finset.mem_inter.mp hx
  obtain ⟨_,_,s⟩ := actual_step ap
  obtain ⟨_,_,t⟩ := actual_step atT
  rw [step,Nat.cast_ofNat] at s
  rw [d4,Nat.cast_ofNat] at t
  have a := apAt_dvd_sub s (low_spec (isAP_nonempty ap)).1 m
  have b := apAt_dvd_sub t n ct
  by_contra! h
  apply miss
  exact apAt_fill s (low_spec (isAP_nonempty ap)).1 (high_spec (isAP_nonempty ap)).1 h.le edge (by omega)

#print axioms aligned
end
end JSP233.CoverParity
