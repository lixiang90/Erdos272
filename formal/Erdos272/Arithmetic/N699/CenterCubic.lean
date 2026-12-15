module

public import Erdos272.Geometry.N699.CenterFill
public import Erdos272.Certificates.N1360.Width1360Price

@[expose] public section
namespace JSP233.CenterFill
set_option autoImplicit false
set_option maxHeartbeats 1400000

def gap (w k : ℕ) := if 6≤k ∧ 7*k≤w then slots k else 0
def core (w k : ℕ) := if 6≤k ∧ k≤36 ∧ 36*k≤w then slots k else 0

theorem triangle_cap {k : ℕ} (lo : 6≤k) : 12*(slots k:ℝ)≤7*(k:ℝ)^2 := by
  have h : 2*slots k ≤ (k+1)*k := by
    rw [slots,Nat.choose_two_right,Nat.add_sub_cancel]
    omega
  have t : 2*(slots k:ℝ)≤(k+1:ℝ)*k := by exact_mod_cast h
  have l : (6:ℝ)≤k := by exact_mod_cast lo
  linarith only [t,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sub_nonneg.mpr l)]

private theorem cubic {z y : ℝ} (hz : 0≤z) (hy : 0≤y) :
    6*z*y^2-8*y^3≤z^3/2 := by
  linarith only [mul_nonneg (sq_nonneg (z-2*y)) (show 0≤z+4*y by positivity)]

/-- A thin class uses the endpoint estimate at one quarter of its
price and the shadow estimate at the remaining three quarters. -/
theorem secondary {w k : ℕ} {a y t : ℝ} (hu : a≤1) (hy : 0≤y) (side : 2*y≤w)
    (size : t+gap w k≤w+y^2 ∨ (t≤w+y^2 ∧ t≤(k:ℝ)*w ∧ gap w k=slots k)) :
    6*(w:ℝ)*(t+gap w k)-8*a*y^3 ≤ 6*(w:ℝ)^2+(3/2-a)*w^3 := by
  have hw := Nat.cast_nonneg (α:=ℝ) w
  have bonus := mul_nonneg (sub_nonneg.mpr hu)
    (sub_nonneg.mpr (pow_le_pow_left₀ (show 0≤2*y by positivity) side 3))
  rcases size with main|⟨full,thin,eq⟩
  · linarith only [bonus,cubic hw hy,mul_le_mul_of_nonneg_left main hw]
  by_cases h : 6≤k ∧ 7*k≤w
  swap
  · rw [gap,ite_eq_right h,Nat.cast_zero]
    linarith only [bonus,cubic hw hy,mul_le_mul_of_nonneg_left full hw]
  have l : 7*(k:ℝ)≤w := by exact_mod_cast h.2
  have sq := pow_le_pow_left₀ (by positivity : 0≤7*(k:ℝ)) l 2
  have small : 84*(gap w k:ℝ)≤(w:ℝ)^2 := by rw [eq]; linarith only [triangle_cap h.1,sq]
  have count : 7*t≤(w:ℝ)^2 := by linarith only [thin,mul_le_mul_of_nonneg_right l hw]
  linarith only [bonus,cubic (by positivity : 0≤3*(w:ℝ)/4) hy,
    mul_le_mul_of_nonneg_left full hw,mul_le_mul_of_nonneg_left count hw,
    mul_le_mul_of_nonneg_left small hw,sq_nonneg (w:ℝ),pow_nonneg hw 3]

theorem principal {w k : ℕ} {a y t x : ℝ} (lo : 831928/1000000≤a)
    (hy : 0≤y) (span : (w:ℝ)≤2*x)
    (size : t+core w k≤w+y^2 ∨ (t≤w+y^2 ∧ t≤(k:ℝ)*w ∧ core w k=slots k)) :
    6*x*(t+core w k)-8*a*y^3 ≤ 6*x*w+722436/1000000*x^3 := by
  have hw := Nat.cast_nonneg (α:=ℝ) w
  have hx : 0≤x := by linarith only [span,hw]
  have big : 6*x*y^2-8*a*y^3 ≤ 722436/1000000*x^3 := by
    linarith only [cubic hx (by positivity : 0≤831928/1000000*y),
      mul_nonneg (sub_nonneg.mpr lo) (pow_nonneg hy 3),pow_nonneg hx 3]
  rcases size with main|⟨full,thin,eq⟩
  · linarith only [big,mul_le_mul_of_nonneg_left main hx]
  by_cases h : 6≤k ∧ k≤36 ∧ 36*k≤w
  swap
  · rw [core,ite_eq_right h,Nat.cast_zero]
    linarith only [big,mul_le_mul_of_nonneg_left full hx]
  have l : 36*(k:ℝ)≤w := by exact_mod_cast h.2.2
  have r : (k:ℝ)≤36 := by exact_mod_cast h.2.1
  have small : (core w k:ℝ)≤w := by
    rw [eq]
    linarith only [triangle_cap h.1,mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α:=ℝ) k),l,hw]
  have count : 9*t≤x^2 := by
    linarith only [thin,mul_le_mul_of_nonneg_right l hw,pow_le_pow_left₀ hw span 2]
  linarith only [mul_le_mul_of_nonneg_left count hx,mul_le_mul_of_nonneg_left small hx,
    mul_nonneg (show 0≤a by linarith only [lo]) (pow_nonneg hy 3),pow_nonneg hx 3]

#print axioms secondary
#print axioms principal
end JSP233.CenterFill
