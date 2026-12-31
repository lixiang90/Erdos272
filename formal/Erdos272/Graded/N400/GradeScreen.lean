module

public import Erdos272.Graded.N400.GradeLeast

@[expose] public section
namespace JSP233.GradeBracket
open StarCompletion APGeometry APCount41 APClasses88404 SourceBridge208 FarCapacity112
open FirstSparseCut20258 GradeTwice
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1700000

/-- Linearize both bounds at r = n − w. If the support is larger, the
lower bound on the number of intervals forces additional unused slots. -/
private theorem combine {n w z r t b v i : ℕ} (size : r≤n) (cap : 4*b+2≤w)
    (dense : w^2+8*n+8≤4*i) (cost : z+t≤r*b+v)
    (area : 4*i≤(n-r+1)^2+4*(n+1+t+r)) :
    (n+(w-2))*z+4*b*i≤(n+(w-2))*v+b*(n*n+6*n+5) := by
  let u := n-r
  have eq : u+r=n := Nat.sub_add_cancel size
  have tight : 4*i≤u^2+6*n+5+2*r+4*t := by
    change 4*i≤(u+1)^2+4*(n+1+t+r) at area
    nlinarith only [area,eq]
  have bound : 4*i≤u^2+8*n+8+4*t := by omega
  have cp : 4*b≤w-2 := by omega
  have gap : b*w≤b*u+t := by
    rcases le_total w u with h|h
    · exact (Nat.mul_le_mul_left _ h).trans (Nat.le_add_right _ _)
    have a := Nat.mul_le_mul_right u h
    have e := Nat.mul_le_mul_left (w-u) (show 4*b≤w by omega)
    nlinarith only [a,bound,dense,e,congrArg (· * b) (Nat.sub_add_cancel h),
      congrArg (· * w) (Nat.sub_add_cancel h)]
  have sq : n*n=u*u+r*(n+u) := by rw [←eq]; ring
  have red : (w-2)+2=w := by omega
  nlinarith only [Nat.mul_le_mul_left (n+(w-2)) cost,Nat.mul_le_mul_left b tight,
    Nat.mul_le_mul_left r gap,Nat.mul_le_mul_right t size,Nat.mul_le_mul_right t cp,
    congrArg (· * b) sq,congrArg (· * (r*b)) red]

def cutoff (n w : ℕ) := (w^2+8*n+8)/4
def coeff (n w a h : ℕ) := 400*h*GradeTwice.count n a/(n+(w-2))
def price (n w a m h : ℕ) :=
  100*h*fixed n a m+100*h*GradeTwice.count n a*(n*n+6*n+5)/(n+(w-2))

theorem screen {n m a w : ℕ} {F A : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    (law : Legal (Ground n) F) (cut : Cut n F m c T) (inF : A⊆F)
    (big : 7≤a) (large : ∀ S∈A,a+1≤MaxAPSize S) (few : ∀ S∈A,Defect S≤1)
    (_lo : 290≤n) (span : 3*n≤5*(w+1) ∧ w≤n) (cap : 4*GradeTwice.count n a+2≤w)
    (many : cutoff n w<(StepAP F 1).card) (h : ℕ) :
    100*(h*(∑ S∈A,Defect S))+coeff n w a h*(StepAP F 1).card≤price n w a m h := by
  let i := (StepAP F 1).card
  let b := GradeTwice.count n a
  let z := ∑ S∈A,Defect S
  let v := fixed n a m
  have high : w ^ 2+8*n+8≤4*i := by
    have := (Nat.div_lt_iff_lt_mul (by decide : 0<4)).mp many
    unfold i
    omega
  have dense : n*n<12*i := by
    have sq := Nat.pow_le_pow_left span.1 2
    have l := span.2
    nlinarith only [sq,high,l,_lo,Nat.zero_le ((w)^2)]
  obtain ⟨r,t,s,cost,area⟩ := least law cut inF big large few dense
  have pair : (n+(w-2))*z+4*b*i≤(n+(w-2))*v+b*(n*n+6*n+5) :=
    combine s cap high cost area
  have rate : coeff n w a h*(n+(w-2))≤400*h*b := Nat.div_mul_le_self ..
  change 100*(h*z)+coeff n w a h*i≤100*h*v+100*h*b*(n*n+6*n+5)/(n+(w-2))
  rw [←Nat.sub_le_iff_le_add']
  apply (Nat.le_div_iff_mul_le (by omega : 0<n+(w-2))).mpr
  rw [Nat.sub_mul]
  apply Nat.sub_le_iff_le_add.mpr
  nlinarith only [Nat.mul_le_mul_left (100*h) pair,Nat.mul_le_mul_right i rate]

end JSP233.GradeBracket
