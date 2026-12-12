module

public import Erdos272.Counting.N2600.FrontierSurplus

@[expose] public section
namespace JSP233.FrontierHeight
open StarCompletion StarResources30 CrossLine30 AffineLine30 LowSteps32
open StaircaseGeometry StaircaseTailBridge29 HarmonicAbel29
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false


/-- A single certificate for estimating the loss with a chosen
multiple of demand. The first alternative uses h ≥ 0. -/
def Fits (t q l c : ℝ) : Prop :=
  let a := 3039/10000+q
  let b := (3029:ℝ)/10000
  let g := 1961/5000+t
  let u := 139/100+t-l
  let v := 373/100+t
  let d := 4*a*b-g^2
  let s := g*v+2*b*u
  let z := 4*b*(c-t-4)-v^2
  0≤t ∧ 0≤q ∧ 0≤l ∧ 0≤c ∧ ((0≤d ∧ s≤0 ∧ 0≤z) ∨ (0<d ∧ s^2≤d*z))

private theorem quadratic {a b g u v z : ℝ} (hb : 0<b)
    (ok : let d := 4*a*b-g^2
          let s := g*v+2*b*u
          let y := 4*b*z-v^2
          (0≤d ∧ s≤0 ∧ 0≤y) ∨ (0<d ∧ s^2≤d*y))
    (h w : ℝ) (hp : 0≤h) : g*h*w+u*h+v*w≤a*h^2+b*w^2+z := by
  let d := 4*a*b-g^2
  let s := g*v+2*b*u
  let y := 4*b*z-v^2
  have bound : 0≤d*h^2-2*s*h+y := by
    change (0≤d ∧ s≤0 ∧ 0≤y) ∨ (0<d ∧ s^2≤d*y) at ok
    rcases ok with ⟨hd,hs,hy⟩|⟨hd,hy⟩
    · nlinarith only [mul_nonneg hd (sq_nonneg h),mul_nonpos_of_nonpos_of_nonneg hs hp,hy]
    apply nonneg_of_mul_nonneg_right _ hd
    nlinarith only [sq_nonneg (d*h-s),hy]
  apply le_of_mul_le_mul_left _ (show 0<4*b by positivity)
  dsimp only [d,s,y] at bound
  nlinarith only [bound,sq_nonneg (2*b*w-g*h-v)]

private theorem coordinates {t q l c : ℝ} (ok : Fits t q l c) {C : Finset (ℕ × ℕ)}
    (valid : ∀ p ∈ C, Valid p) (hl : 2≤Height C) (hr : 2≤Width C)
    (left : Height C≤720896) (right : Width C≤720896) :
    (1+t)*((Family C).card:ℝ) ≤ (PrimitivePool (Family C)).card+
      q*(Height C:ℝ)^2+l*(Height C:ℝ)+c := by
  have src := FrontierSurplus.actual valid hl hr left right
  have bill := quadratic (a:=3039/10000+q) (b:=3029/10000)
    (g:=1961/5000+t) (u:=139/100+t-l) (v:=373/100+t) (z:=c-t-4)
    (by norm_num) ok.2.2.2.2 (Height C) (Width C) (Nat.cast_nonneg _)
  have rect : ((Family C).card : ℝ) ≤ ((Height C:ℝ)+1)*((Width C:ℝ)+1) := by
    exact_mod_cast QuantitativeTail31.family_card_le_rectangle C
  dsimp only at src
  nlinarith only [bill,src,mul_le_mul_of_nonneg_left rect ok.1]

/-- Use the actual ground position to bound the left extent of one active
class of progressions of spacing (d). -/
theorem actual_class {t j u v : ℝ} (ok : Fits t j u v) {N c d : ℕ} (hi : N≤720896) {F : Finset (Finset ℤ)} (hc : (c : ℤ) ∈ Ground N)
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
end JSP233.FrontierHeight
