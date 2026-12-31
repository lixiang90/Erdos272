module

public import Erdos272.Graded.N400.GradeRectangle
public import Erdos272.Counting.N2300.ClippedDemand
import all Erdos272.Graded.N400.GradeRectangle

@[expose] public section
namespace JSP233.GradeFar
open StaircaseGeometry StaircaseCertificate StaircaseSupply StaircaseTailBridge29
open TotientRows208 FrontierDensity208 LocalizedMiddle208 CoprimeDensity52 ResourceSymmetry56
open ClippedLoss (phi)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2700000

/-- In a row of maximum rightward length w only these many positive
pairs can span more than 14/25 of the whole ground. -/
def loss (w : ℕ) := (w-112*(w+2)/200).choose 2

private theorem small_axis {h : ℕ} (lo : 2≤h) (hi : h≤698) :
    h^2+2*h ≤ 4*phi h := by
  by_cases lt : h≤14
  · have ok : ∀ i∈Finset.Icc 2 14, i^2+2*i≤4*phi i := by decide +kernel
    exact ok _ (Finset.mem_Icc.mpr ⟨lo,lt⟩)
  have a := ClippedLoss.lower lo (by omega)
  have n : (15:ℝ)≤h := by exact_mod_cast (show 15≤h by omega)
  exact_mod_cast (show (h:ℝ)^2+2*h≤4*phi h by linarith only [a,n,sq_nonneg ((h:ℝ)-15)])

private def fee (h w : ℕ) := phi h+phi w+(coprimeRectangle w h).card

private theorem paid {h w : ℕ} (lo : 2≤h) (hi : w≤698) (fit : 112*(h+w)<200*(w-1)) :
    h*w+h+w+loss w ≤ fee h w := by
  have low : 5≤w := by omega
  by_cases narrow : w-h<6
  · have exactFee : ∀ i∈Finset.Icc 5 15, ∀ j∈Finset.Icc (max 2 (i-5)) (i-3),
        112*(j+i)<200*(i-1) → j*i+j+i+loss i ≤ fee j i := by decide +kernel
    exact exactFee w (Finset.mem_Icc.mpr (by omega)) h (Finset.mem_Icc.mpr (by omega)) fit
  have save : (6:ℝ)≤((w-h:ℕ):ℝ) := by exact_mod_cast (show 6≤w-h by omega)
  have y : w^2+2*w+2*loss w+2≤4*phi w+6 := by
    by_contra! thin
    have narrow : w≤124 := by
      by_contra! big
      have a := ClippedLoss.lower (by omega : 2≤w) (by omega)
      have grow : (125:ℝ)≤w := by exact_mod_cast big
      have e : 200*(w-112*(w+2)/200)≤88*w := by omega
      have left : 200*(w-112*(w+2)/200-1)≤88*w-200 := by omega
      have q := Nat.mul_le_mul e left
      unfold loss at thin
      rw [Nat.choose_two_right] at thin
      have total : 4*phi w+6<w^2+2*w+(w-112*(w+2)/200)*(w-112*(w+2)/200-1)+2 := by omega
      have s : 4*(phi w:ℝ)+6<(w:ℝ)^2+2*w+((w-112*(w+2)/200:ℕ):ℝ)*((w-112*(w+2)/200-1:ℕ):ℝ)+2 :=
        by exact_mod_cast total
      have t : 200*((w-112*(w+2)/200:ℕ):ℝ)*(200*((w-112*(w+2)/200-1:ℕ):ℝ))≤
          (88*(w:ℝ))*(88*w-200) := by
        rw [←show ((88*w-200:ℕ):ℝ)=88*(w:ℝ)-200 by rw [Nat.cast_sub (by omega)]; push_cast; rfl]
        exact_mod_cast q
      linarith only [t,s,a,grow,sq_nonneg ((w:ℝ)-125)]
    have cases : ∀ j∈Finset.Icc 5 124, j^2+2*j+2*loss j+2≤4*phi j+6 := by decide +kernel
    exact (cases w (Finset.mem_Icc.mpr ⟨low,narrow⟩)).not_gt thin
  have id {t : ℕ} (two : 2≤t) : phi t = 1+TotientTriangle t := by
    have eq : Finset.Icc 1 t=insert 1 (Finset.Icc 2 t) := by
      ext i; simp only [Finset.mem_Icc,Finset.mem_insert]; omega
    unfold phi TotientTriangle
    rw [eq,Finset.sum_insert (by simp),Nat.totient_one]
  have x := small_axis lo (by omega)
  unfold fee
  rw [id lo,id (by omega : 2≤w)]
  rw [id lo] at x
  rw [id (by omega : 2≤w)] at y
  have a := (Nat.cast_le (α:=ℝ)).mpr x
  have b := (Nat.cast_le (α:=ℝ)).mpr y
  push_cast at a b
  exact_mod_cast (show (h:ℝ)*w+h+w+loss w ≤
      1+(TotientTriangle h:ℝ)+(1+TotientTriangle w)+(coprimeRectangle w h).card by
    linarith only [a,b,save,GradeRectangle.box lo (by omega : 2≤w)])

theorem rectangle {C : Finset (ℕ×ℕ)} (valid : ∀ p∈C, Valid p)
    (lo : 2≤Height C) (hi : Width C≤698)
    (fit : 112*(Height C+Width C)<200*(Width C-1)) :
    C.card+loss (Width C)≤(PrimitivePool (Family C)).card := by
  have bound := paid lo hi fit
  unfold fee at bound
  have e := ClippedDemand.rectangle valid lo (by omega)
  omega

end JSP233.GradeFar
