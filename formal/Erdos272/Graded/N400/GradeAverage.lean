module

public import Erdos272.Graded.N400.GradeBalance

@[expose] public section
namespace JSP233.GradeContact
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- In both bounds the denominator is linear and the numerator is
quadratic in the largest mark multiplicity. -/
def ends (k D p f a b c h : ℕ) :=
  D+h+h*((k-1)*(a*D+b*h-c))/(p*h-f)

def cap (k B D p f a b c t u : ℕ) :=
  max (2*(k*D+B)+k*t)
    (max (ends k D p f a b c (t+1)) (ends k D p f a b c u))

def threshold (k B D L : ℕ) :=
  max (L+(k-1)*L*(D+L-1)/(k*D+2*B-(k-1)*(L-1))) ((2*k+1)*L/(k+2))

def limit (k B D L u : ℕ) :=
  let r := min (2*(k*D+B)+k*u) (cap k B D 1 L 1 1 1 (threshold k B D L) u)
  if k=2 ∨ k=3 then min r (cap k B D (9-k) (9*L) 9 4 0 (k*L) u) else r

variable {B D k L h u v z t q r p f a b c : ℕ}

private theorem endpoints (lo : f<p*v) (cost : c≤a*D+b*v) (lb : v≤h) (hb : h≤u)
    (left : ends k D p f a b c v≤q) (right : ends k D p f a b c u≤q) :
    ends k D p f a b c h≤q := by
  by_cases l : v=h
  · rwa [←l]
  by_cases j : h=u
  · rwa [j]
  have test (x : ℕ) (w : f<p*x) :
      ends k D p f a b c x<q+1 ↔
        (p*x-f)*(D+x)+x*((k-1)*(a*D+b*x-c))<(p*x-f)*(q+1) := by
    rw [ends,←Nat.lt_sub_iff_add_lt',Nat.div_lt_iff_lt_mul (by omega : 0<p*x-f),
      Nat.sub_mul (q+1) (D+x),Nat.lt_sub_iff_add_lt',Nat.mul_comm (D+x),Nat.mul_comm (q+1)]
  have ph := lo.trans_le (Nat.mul_le_mul_left p lb)
  have pu := ph.trans_le (Nat.mul_le_mul_left p hb)
  have ch := cost.trans (Nat.add_le_add_left (Nat.mul_le_mul_left b lb) _)
  have cu := ch.trans (Nat.add_le_add_left (Nat.mul_le_mul_left b hb) _)
  have leftPay := (test v lo).mp (by omega)
  have rightPay := (test u pu).mp (by omega)
  apply Nat.le_of_lt_succ
  rw [test h ph]
  have ident : (u-h)*((p*v-f)*(D+v)+v*((k-1)*(a*D+b*v-c)))+
      (h-v)*((p*u-f)*(D+u)+u*((k-1)*(a*D+b*u-c))) =
      (u-v)*((p*h-f)*(D+h)+h*((k-1)*(a*D+b*h-c)))+
        (u-h)*(h-v)*(u-v)*(p+(k-1)*b) := by
    generalize k-1=m
    zify [hb,lb,lb.trans hb,lo.le,ph.le,pu.le,cost,ch,cu]
    ring
  have sum := Nat.add_lt_add (Nat.mul_lt_mul_of_pos_left leftPay (by omega : 0<u-h))
    (Nat.mul_lt_mul_of_pos_left rightPay (by omega : 0<h-v))
  rw [ident] at sum
  have eq : (u-h)*(p*v-f)+(h-v)*(p*u-f)=(u-v)*(p*h-f) := by
    zify [hb,lb,lb.trans hb,lo.le,ph.le,pu.le]
    ring
  rw [←Nat.mul_assoc (u-h),←Nat.mul_assoc (h-v),←Nat.add_mul,eq,Nat.mul_assoc (u-v) (p*h-f)] at sum
  exact Nat.lt_of_mul_lt_mul_left ((Nat.le_add_right _ _).trans_lt sum)

private theorem envelope (bound : h≤u) (ordinary : r≤2*(k*(D+z)+(B+z))+k*h)
    (start : f<p*(t+1)) (off : c≤a*D+b*(t+1))
    (slope : t<h → h*((k-1)*a)≤(2*k+1)*(p*h-f))
    (cross : (p*h-f)*r≤(p*h-f)*(D+z+h)+h*((k-1)*(a*(D+z)+b*h-c))) :
    r≤cap k B D p f a b c t u+2*(k+1)*z := by
  by_cases few : h≤t
  · apply le_trans _ (Nat.add_le_add_right (show 2*(k*D+B)+k*t≤cap k B D p f a b c t u
      from le_max_left ..) (2*(k+1)*z))
    linarith only [ordinary,Nat.mul_le_mul_left k few]
  have lb : t+1≤h := by omega
  have pos := start.trans_le (Nat.mul_le_mul_left p lb)
  have cost := off.trans (Nat.add_le_add_left (Nat.mul_le_mul_left b lb) _)
  have fee : ends k D p f a b c h≤cap k B D p f a b c t u :=
    endpoints start off lb bound ((le_max_left ..).trans (le_max_right ..))
      ((le_max_right ..).trans (le_max_right ..))
  have eq : a*(D+z)+b*h-c=a*D+b*h-c+a*z := by rw [Nat.mul_add];omega
  rw [eq] at cross
  have shift := Nat.mul_le_mul_right z (slope (by omega))
  apply le_trans _ (Nat.add_le_add_right fee (2*(k+1)*z))
  unfold ends
  rw [Nat.add_right_comm (D+h),←Nat.sub_le_iff_le_add',Nat.le_div_iff_mul_le
    (by omega : 0<p*h-f),Nat.sub_mul,Nat.sub_le_iff_le_add]
  generalize p*h-f=denom at *
  generalize k-1=e at *
  linarith only [cross,shift]

theorem combine (bound : h≤u)
    (ordinary : r≤2*(k*(D+z)+(B+z))+k*h)
    (cross : (h-L)*r≤(h-L)*(D+z+h)+h*((k-1)*(D+z+h-1)))
    (both : (9*h-(9*L+k*h))*r≤(9*h-(9*L+k*h))*(D+z+h)+h*((k-1)*(9*(D+z)+4*h))) :
    r≤limit k B D L u+2*(k+1)*z := by
  have base : r≤min (2*(k*D+B)+k*u) (cap k B D 1 L 1 1 1 (threshold k B D L) u)+
      2*(k+1)*z := by
    rw [←min_add_add_right]
    refine le_min (by linarith only [ordinary,Nat.mul_le_mul_left k bound]) ?_
    have big : L<threshold k B D L+1 :=
      Nat.lt_succ_of_le ((Nat.le_add_right L _).trans (le_max_left ..))
    apply envelope bound ordinary (by omega) (by omega) _ (by simpa only [one_mul] using cross)
    intro hs
    have low : (2*k+1)*L/(k+2)<h := (le_max_right ..).trans_lt hs
    rw [Nat.div_lt_iff_lt_mul (by omega : 0<k+2),Nat.mul_comm h] at low
    rw [one_mul,mul_one,Nat.mul_sub (2*k+1) h L]
    have cost : h*(k-1)+L*(2*k+1)≤(2*k+1)*h := by
      cases k <;> simp only [Nat.zero_sub,Nat.mul_zero,Nat.succ_sub_one] at * <;>
        nlinarith only [low,big,hs]
    rw [Nat.mul_comm L] at cost
    omega
  unfold limit
  dsimp only
  split
  swap
  · exact base
  rename_i small
  rw [←min_add_add_right]
  refine le_min base (envelope bound ordinary ?_ (Nat.zero_le _) ?_ ?_)
  · rcases small with rfl|rfl <;> omega
  · intro tall
    rcases small with rfl|rfl <;> omega
  · rw [Nat.sub_zero, Nat.sub_mul 9 k h]
    rwa [Nat.add_comm (9*L),←Nat.sub_sub] at both

end JSP233.GradeContact
