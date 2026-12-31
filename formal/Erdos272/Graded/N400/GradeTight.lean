module

public import Erdos272.Graded.N400.GradeSieve
import all Erdos272.Graded.N400.GradeTwice

@[expose] public section
namespace JSP233.GradeMinor
open StarCompletion APGeometry SourceBridge208 NearAP36 IntrinsicTriples208
open ActualRun200000 CorePairHull200000 IndexedCorePairs200000
open TwoMarksSieve PrimePairResidue200000
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {x y d p : ℤ} {S P : Finset ℤ} {a s g : ℕ} {r : ℤ} {U T : ℕ → Prop}

/-- Any run through an exterior point has at most four terms off the
core. The remaining terms on a common line are s positions apart. -/
theorem run_bound (w : Scale d p x y) (hx : x∈S) (ap : APAt d p P)
    (few : (S\P).card≤4) (step : 2≤w.s) :
    let R := Run S w.h x
    R.card≤(if w.s=2 then 9 else if w.s=3 then 7 else 6) ∧
      (∀ u∈R,∀ v∈R,v-u≤w.h*((R.card:ℤ)-1)) ∧
      (R.card=9 → S\P⊆R) := by
  dsimp only
  let R := Run S w.h x
  let J := R∩P
  have first : x∈R := run_mem w.pos hx
  have atR := run_at w.pos hx
  have ne : R.Nonempty := ⟨x,first⟩
  have diff := (Finset.card_le_card (show R\P⊆S\P from
    Finset.sdiff_subset_sdiff (run_subset S w.h x) (Finset.Subset.refl _))).trans few
  have total : (R\P).card+J.card=R.card := Finset.card_sdiff_add_card_inter ..
  have metric (u) (hu : u∈R) (v) (hv : v∈R) : v-u≤w.h*((R.card:ℤ)-1) := by
    rw [←apAt_span_eq atR ne]
    exact sub_le_sub (R.le_max' _ hv) (R.min'_le _ hu)
  have h : J.card≤(if w.s=2 then 5 else if w.s=3 then 3 else 2) := by
    by_cases zero : J.card=0
    · split_ifs <;> omega
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0<J.card by omega)
    have hit := Finset.mem_inter.mp hz
    have line : APAt d z J := GradeTwice.tiled (apAt_rebase atR hit.1) (apAt_rebase ap hit.2)
      ⟨w.s,w.step⟩
    have nj : J.Nonempty := ⟨z,hz⟩
    have span : d*((J.card:ℤ)-1)≤w.h*((R.card:ℤ)-1) := by
      rw [←apAt_span_eq line nj,←apAt_span_eq atR ne]
      exact sub_le_sub (R.le_max' _ (Finset.mem_inter.mp (J.max'_mem nj)).1)
        (R.min'_le _ (Finset.mem_inter.mp (J.min'_mem nj)).1)
    conv at span => lhs; lhs; rw [w.step]
    rw [mul_assoc] at span
    have upper := (mul_le_mul_iff_right₀ w.pos).mp span
    have := mul_le_mul_of_nonneg_right (show (2:ℤ)≤w.s by omega)
      (show 0≤(J.card:ℤ)-1 by omega)
    split
    · omega
    next neq =>
      have := mul_le_mul_of_nonneg_right (show (3:ℤ)≤w.s by omega)
        (show 0≤(J.card:ℤ)-1 by omega)
      split
      · omega
      next ne3 =>
        have := mul_le_mul_of_nonneg_right (show (4:ℤ)≤w.s by omega)
          (show 0≤(J.card:ℤ)-1 by omega)
        omega
  change R.card≤_ ∧ _
  refine ⟨by split_ifs at * <;> omega,metric,?_⟩
  · intro eq
    change R.card=9 at eq
    have : J.card≤5 := by split_ifs at h <;> omega
    have eq' : R\P=S\P := Finset.eq_of_subset_of_card_le
      (Finset.sdiff_subset_sdiff (run_subset S w.h x) (Finset.Subset.refl _)) (by omega)
    rw [←eq']
    exact Finset.sdiff_subset

/-- If the half-step run spans four whole steps, all four exterior
points lie on it. Any covering progression alternates between the
lattices and its odd step is at most three half-steps. -/
private theorem short_cover (w : Scale d p x y) (two : w.s=2)
    (ap : APAt d p P) (ex : x∈S\P) (ey : y∈S\P)
    {i j : ℕ} (xi : p+d*i∈P) (xj : p+d*j∈P)
    (box : ∀ z∈S\P,p+d*i≤z ∧ z≤p+d*j) (span : p+d*j-(p+d*i)=8*w.h) (t : ℕ) :
    ¬2∣divs w t ∧ divs w t≤3 := by
  have odd {z b : ℤ} (e : z∈S\P) (term : z-p=w.h*b) : ¬(2:ℤ)∣b := by
    rintro ⟨u,rfl⟩
    have off := Finset.mem_sdiff.mp e
    refine off.2 (apAt_fill ap xi xj (box z e).1 (box z e).2 ?_)
    have dv : d∣z-p := ⟨u,by rw [term,← mul_assoc]; exact congrArg (· * u) (by simpa only [two,Nat.cast_ofNat] using w.step.symm)⟩
    rw [show z-(p+d*i)=z-p-d*i by ring]
    exact dvd_sub dv (dvd_mul_right ..)
  have left := odd ex w.base
  have right := odd (b:=w.r+w.g) ey (by rw [mul_add,←w.base,←w.dist];omega)
  have even : 2∣w.g := by omega
  have off : ¬2∣divs w t := by
    intro eq
    have b := (Int.natCast_dvd_natCast.mpr eq).trans (Int.gcd_dvd_right (w.g:ℤ) (w.r-(w.s:ℤ)*t))
    rw [two,Nat.cast_ofNat] at b
    omega
  have gp : w.g≤8 := by
    have a := box x ex
    have b := box y ey
    have z := w.dist
    have := (mul_le_mul_iff_right₀ w.pos).mp (show w.h*(w.g:ℤ)≤w.h*8 by omega)
    omega
  have v := Nat.le_of_dvd w.length (((Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega)))).mul_dvd_of_dvd_of_dvd
    even (w.divides t))
  exact ⟨off,by omega⟩

theorem tight (w : Scale d p x y) (two : w.s=2) (ap : APAt d p P)
    (few : (S\P).card≤4) (ex : x∈S\P) (ey : y∈S\P)
    {i j : ℕ} (xi : p+d*i∈P) (xj : p+d*j∈P)
    (ti : Touch S w i) (tj : Touch S w j) (len : j-i=4)
    (inside : ∀ t : ℕ, t<10 → p+d*t∈P)
    (cover : ∀ t,t<10 → ¬U t → p+d*t∈Run S (w.h*divs w t) x) :
    3≤((Finset.range 10).filter U).card := by
  let R := Run S w.h x
  have hx := (Finset.mem_sdiff.mp ex).1
  obtain ⟨lim,metric,fill⟩ := run_bound w hx ap few two.ge
  rw [ite_eq_left two] at lim
  change R.card≤9 at lim
  change ∀ u∈R,∀ v∈R,v-u≤w.h*((R.card:ℤ)-1) at metric
  have step : d=2*w.h := w.step.trans (by rw [two,Nat.cast_ofNat,mul_comm])
  have span : p+d*j-(p+d*i)=8*w.h := by
    rw [show p+d*j-(p+d*i)=d*((j:ℤ)-i) by ring,show (j:ℤ)-i=4 by omega]
    omega
  have width : w.h*((R.card:ℤ)-1)=8*w.h := by
    have h := metric _ ti.2.1 _ tj.2.1
    have z := mul_le_mul_of_nonneg_left (show (R.card:ℤ)-1≤8 by omega) w.pos.le
    omega
  have all : S\P⊆R := fill (by
    rw [mul_comm 8] at width
    have := mul_left_cancel₀ w.pos.ne' width
    change R.card=9; omega)
  have box (z) (hz : z∈S\P) : p+d*i≤z ∧ z≤p+d*j := by
    have h := metric _ (all hz) _ tj.2.1
    have r := metric _ ti.2.1 _ (all hz)
    omega
  have inc : (Finset.range 10).filter (fun t => ¬U t) ⊆ Finset.Icc (i-1) (j+1) := by
    intro t ht
    obtain ⟨h,bad⟩ := Finset.mem_filter.mp ht
    have t0 := Finset.mem_range.mp h
    have pt := inside t t0
    let e := w.h*(divs w t:ℤ)
    obtain ⟨odd,tiny⟩ := short_cover w two ap ex ey xi xj box span t
    have pos : 0<e := mul_pos w.pos (by exact_mod_cast (by omega : 0<divs w t))
    have small : e≤3*w.h := by
      rw [mul_comm 3]
      exact mul_le_mul_of_nonneg_left (by omega) w.pos.le
    have nd : ¬d∣e := by
      intro dv
      have dv := (dvd_of_eq w.step.symm).trans dv
      rw [two,Nat.cast_ofNat] at dv
      exact odd (Int.natCast_dvd_natCast.mp ((mul_dvd_mul_iff_left w.pos.ne').mp dv))
    have atR := run_at pos hx
    have first := run_mem pos hx
    have mid := cover _ t0 bad
    have bx := box x ex
    rw [Finset.mem_Icc]
    constructor
    · by_contra! low
      have gap : p+d*t+2*d≤p+d*i := by
        rw [add_assoc,add_le_add_iff_left,mul_comm 2,←mul_add]
        exact mul_le_mul_of_nonneg_left (by omega) ap.1.le
      have z := apAt_fill atR mid first (show p+d*t≤p+d*t+e by omega) (by omega) (by simp)
      have ext : p+d*t+e∈S\P := Finset.mem_sdiff.mpr ⟨run_subset S e x z,fun m =>
        nd (by simpa using apAt_dvd_sub ap pt m)⟩
      have := box _ ext
      omega
    · by_contra! high
      have gap : p+d*j+2*d≤p+d*t := by
        rw [add_assoc,add_le_add_iff_left,mul_comm 2,←mul_add]
        exact mul_le_mul_of_nonneg_left (by omega) ap.1.le
      have z := apAt_fill atR first mid (show x≤p+d*t-e by omega) (by omega)
        (by rw [sub_right_comm];exact dvd_sub (apAt_dvd_sub atR first mid) dvd_rfl)
      have ext : p+d*t-e∈S\P := Finset.mem_sdiff.mpr ⟨run_subset S e x z,fun m =>
        nd (by simpa using apAt_dvd_sub ap m pt)⟩
      have := box _ ext
      omega
  have h := Finset.card_le_card inc
  rw [Nat.card_Icc] at h
  have eq := Finset.card_filter_add_card_filter_not (s:=Finset.range 10) U
  rw [Finset.card_range] at eq
  omega

end
end JSP233.GradeMinor
