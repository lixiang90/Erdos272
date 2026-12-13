module

public import Erdos272.Counting.N1200.DescentProfileCount

@[expose] public section
namespace JSP233.DescentHeight
open StarCompletion StarResources30 CrossLine30 AffineLine30 LowSteps32
open StaircaseGeometry StaircaseTailBridge29 HarmonicAbel29
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false


/-- The translated triangle only charges half the difference of the
two side lengths. A linear test in each orientation absorbs this term. -/
def Fits (t q l c : ℝ) : Prop :=
  let a := 28787/100000+q
  let b := (28787:ℝ)/100000
  let g := 9/25+t
  let y := fun v : ℝ => g*v ≤ 2*b*(l+v-2*(1+t)) ∧ v^2 ≤ 4*b*(c-t-4)
  0≤t ∧ 0≤q ∧ 0≤l ∧ 0≤c ∧ g^2≤4*a*b ∧ y (1/2+t) ∧ y (3/2+t)

private theorem quad {t q l c v : ℝ} (ok : Fits t q l c)
    (side : (9/25+t)*v≤2*(28787/100000)*(l+v-2*(1+t)) ∧
      v^2≤4*(28787/100000)*(c-t-4))
    (h w : ℝ) (hp : 0≤h) :
    (9/25+t)*h*w+(2*(1+t)-v-l)*h+v*w ≤
      (28787/100000+q)*h^2+28787/100000*w^2+(c-t-4) := by
  have d := mul_le_mul_of_nonneg_right ok.2.2.2.2.1 (sq_nonneg h)
  have s := mul_le_mul_of_nonneg_right side.1 hp
  linarith only [s,d,side.2,sq_nonneg (2*(28787/100000)*w-(9/25+t)*h-v)]

private theorem coordinates {t q l c : ℝ} (ok : Fits t q l c) {C : Finset (ℕ × ℕ)}
    (valid : ∀ p ∈ C, Valid p) (hl : 2≤Height C) (hr : 2≤Width C)
    (left : Height C≤1263) (right : Width C≤1263) :
    (1+t)*((Family C).card:ℝ) ≤ (PrimitivePool (Family C)).card+
      q*(Height C:ℝ)^2+l*(Height C:ℝ)+c := by
  have src := DescentCount.actual valid hl hr left right
  have rect : ((Family C).card : ℝ) ≤ ((Height C:ℝ)+1)*((Width C:ℝ)+1) := by
    exact_mod_cast QuantitativeTail31.family_card_le_rectangle C
  have demand := mul_le_mul_of_nonneg_left rect ok.1
  dsimp only at src
  rcases le_total (Height C : ℝ) (Width C : ℝ) with le|le
  · rw [abs_of_nonneg (sub_nonneg.mpr le)] at src
    have eq := quad ok ok.2.2.2.2.2.2 (Height C) (Width C) (Nat.cast_nonneg _)
    linarith only [eq,src,demand]
  rw [abs_of_nonpos (sub_nonpos.mpr le)] at src
  have eq := quad ok ok.2.2.2.2.2.1 (Height C) (Width C) (Nat.cast_nonneg _)
  linarith only [eq,src,demand]

/-- Use the actual ground position to bound the left extent of one active
class of progressions of spacing (d). -/
theorem actual_class {t j u v : ℝ} (ok : Fits t j u v) {N c d : ℕ} (hi : N≤1263) {F : Finset (Finset ℤ)} (hc : (c : ℤ) ∈ Ground N)
    (hd : 0 < d) (ground : ∀ S ∈ F, S ⊆ Ground N) (ap : ∀ S ∈ F, IsAP S)
    (root : Rooted F (c : ℤ)) (large : ∀ S ∈ F, 4 ≤ S.card)
    (active : (d : ℤ) ∈ APActiveSteps (c : ℤ) F) :
    let U := StepClass F (trueStep (c : ℤ)) (d : ℤ)
    (1+t)*(U.card : ℝ) ≤ (gcdStepPool (c : ℤ) (d : ℤ) U).card+
      j*(((c : ℝ)-1)/d)^2+u*(((c : ℝ)-1)/d)+v := by
  have dz : (0 : ℤ) < d := by exact_mod_cast hd
  have dr : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨C,eq,valid,bounds⟩ :=
    actual_class_coordinates N (c : ℤ) F ground ap root large hc d hd
  have arm (x : ℤ) (hit : ∃ S ∈ StepClass F (trueStep (c : ℤ)) (d : ℤ),
      affine (c : ℤ) (d : ℤ) x ∈ S) : ∃ p ∈ C, x ∈ Window p.1 p.2 := by
    rw [←eq] at hit
    obtain ⟨S,hS,hx⟩ := hit
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hT
    exact ⟨p,hp,(mem_mapSet _ _ dz _ _).mp hx⟩
  obtain ⟨_,left,right⟩ := Finset.mem_filter.mp active
  obtain ⟨u,hu,xu⟩ := arm (-2) (by simpa [affine,sub_eq_add_neg,mul_comm] using left)
  obtain ⟨v,hv,yv⟩ := arm 2 (by simpa [affine,mul_comm] using right)
  have thickL : 2 ≤ Height C := by
    have e := (mem_window _ _ _).mp xu
    have le : u.1 ≤ Height C := Finset.le_sup (f := Prod.fst) hu
    omega
  have thickR : 2 ≤ Width C := by
    have e := (mem_window _ _ _).mp yv
    have le : v.2 ≤ Width C := Finset.le_sup (f := Prod.snd) hv
    omega
  have cap : Height C ≤ leftCapacity (c : ℤ)/d :=
    Finset.sup_le (fun p hp => (Nat.le_div_iff_mul_le hd).mpr (bounds p hp).1)
  have natBound := (Nat.le_div_iff_mul_le hd).mp cap
  have one : 1 ≤ c := by exact_mod_cast ((mem_ground N _).mp hc).1
  have a : leftCapacity (c : ℤ) = c-1 := by unfold leftCapacity; omega
  rw [a] at natBound
  have height : (Height C : ℝ) ≤ ((c : ℝ)-1)/d := by
    apply (le_div_iff₀ dr).mpr
    have hz : (Height C : ℝ)*d ≤ (c-1 : ℕ) := by exact_mod_cast natBound
    simpa only [Nat.cast_sub one,Nat.cast_one] using hz
  have square := mul_self_le_mul_self (Nat.cast_nonneg (α := ℝ) (Height C)) height
  have q := mul_le_mul_of_nonneg_left square ok.2.1
  have l := mul_le_mul_of_nonneg_left height ok.2.2.1
  have right : Width C≤rightCapacity N (c:ℤ)/d :=
    Finset.sup_le (fun p hp => (Nat.le_div_iff_mul_le hd).mpr (bounds p hp).2)
  have x := right.trans (Nat.div_le_self _ _)
  have y := cap.trans (Nat.div_le_self _ _)
  unfold rightCapacity at x
  unfold leftCapacity at y
  have := (mem_ground N _).mp hc
  have src := coordinates ok valid thickL thickR (by omega) (by omega)
  dsimp only
  rw [←eq,mapFamily_card _ _ dz,gcdStepPool_mapFamily_card _ _ dz]
  linarith only [src,q,l]

#print axioms actual_class
end
end JSP233.DescentHeight
