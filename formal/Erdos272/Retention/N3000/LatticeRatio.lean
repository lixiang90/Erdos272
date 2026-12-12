module

public import Erdos272.Retention.N6500.RowHall

@[expose] public section
namespace JSP233.LatticeRatio
open PrimorialRatio39 RowSupply
set_option autoImplicit false

structure AtRoot (N c L R : ℕ) : Prop where
  left : 1000*L≤267*N
  width : 1000*(L+(N-R))≤449*N
  gap : 6*L+(N-R)≤N+5*c
  topN : N<5000
  reach : 3*(N-R)+c≤N

theorem AtRoot.bounds {N c L R d : ℕ} (g : AtRoot N c L R) (hc : c<L) (rn : R≤N)
    (hd : 0<d) (hs : d≤L-c) :
    6≤(R-c)/d ∧ 6*((L-c)/d)≤(R-c)/d ∧ 2*(((L-c)/d+1)+((c-1)/d))≤(R-c)/d+2 := by
  obtain ⟨left,width,gap,_,_⟩ := g
  have ratio : 2*L≤(R-c) := by omega
  have rem := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self ((R-c)/d))
  have sum : 2*((L-c)/d+(c-1)/d)<((R-c)/d+1) := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le d)
    nlinarith only [Nat.div_mul_le_self (L-c) d,Nat.div_mul_le_self (c-1) d,
      ratio,show L-c+(c-1)≤L by omega,rem]
  have first : 6*((L-c)/d)≤(R-c)/d := by
    rw [Nat.le_div_iff_mul_le hd,Nat.mul_assoc]
    have := Nat.div_mul_le_self (L-c) d
    omega
  have one : 1≤(L-c)/d := (Nat.le_div_iff_mul_le hd).mpr (by simpa)
  omega

theorem AtRoot.prefix {N c L R : ℕ} (g : AtRoot N c L R) (hc : c<L) (lr : L≤R) (rn : R≤N)
    (d h m : ℕ) (hd : 0<d) (hs : d≤L-c) (hmR : R<c+m*d) (hmN : c+m*d≤N)
    (half : R+c<2*(c+h*d)) : ∃ j, L≤c+j*d ∧ j≤h ∧ Nat.Coprime j m := by
  have reach := g.reach
  have gap := g.gap
  obtain ⟨j,l,u,cop⟩ := third (N:=N-c) (c:=0) (L:=L-c) (R:=R-c) (m:=m) (h:=h)
    (by omega) (by omega) (by omega) (by omega) hd (by omega) (by omega) (by omega) (by omega)
  exact ⟨j,by omega,u,cop⟩

#print axioms AtRoot.bounds
end JSP233.LatticeRatio
