module

public import Erdos272.Counting.N1000.VisibleClass

@[expose] public section
namespace JSP233.VisibleWindow
open StrideWindow ConcentratedPopulation20258
set_option autoImplicit false

/-- The largest discount on the flat bound which can be paid at
rate r per available site. The units are hundredths of a mark. -/
def blend (R C M r d : ℕ) :=
  100*R - (R-C) * min (100*M) (r*d) / M

theorem interpolate {x b R C M A d : ℕ} (r : ℕ)
    (old : x≤b+R) (new : x≤b+C+M*(A/d)) :
    100*x≤100*b+blend R C M r d+r*A := by
  unfold blend
  by_cases low : C≤R
  swap
  · rw [Nat.sub_eq_zero_of_le (by omega : R≤C),Nat.zero_mul,Nat.zero_div,Nat.sub_zero]
    omega
  by_cases pos : 0<M
  swap
  · rw [Nat.eq_zero_of_not_pos pos,Nat.div_zero,Nat.sub_zero]
    omega
  let u := min (100*M) (r*d)
  have hu : u≤100*M := min_le_left ..
  have room : u*(A/d)≤r*A := calc
    _ ≤ r*d*(A/d) := Nat.mul_le_mul_right _ (min_le_right ..)
    _ ≤ _ := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_div_le A d)
  have cut := Nat.div_mul_le_self ((R-C)*u) M
  have main : 100*x+(R-C)*u/M ≤ 100*b+100*R+r*A := by
    apply Nat.le_of_mul_le_mul_right _ pos
    have a := Nat.mul_le_mul_left (100*M-u) old
    have h := Nat.mul_le_mul_left u new
    have c := Nat.mul_le_mul_right M room
    have e := Nat.sub_add_cancel hu
    have f := Nat.sub_add_cancel low
    change (100*x+(R-C)*u/M)*M≤_
    linarith only [a,h,c,cut,congrArg (fun z => z*x) e,
      congrArg (fun z => z*b) e,congrArg (fun z => z*R) e,congrArg (fun z => z*u) f]
  dsimp only [u] at main
  omega

def prior (n a k top d : ℕ) :=
  perStride n a k top d - (if d≤second n a k then rebate n a k else 0)
    - TwinMarks.extra n a k top d - n*occupancy n a k d

def amount (n a k top r d : ℕ) :=
  blend (prior n a k top d) (fixedPart n a k d) (scale n a k d) r d

def total (n a k top r : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => total n a k top r d+amount n a k top r (d+1)

theorem total_eq (n a k top r D : ℕ) :
    total n a k top r D=∑ d∈Finset.Icc 1 D,amount n a k top r d := by
  induction D with
  | zero => simp [total]
  | succ d ih => rw [total,Finset.sum_Icc_succ_top (by omega),ih]

#print axioms interpolate
end JSP233.VisibleWindow
