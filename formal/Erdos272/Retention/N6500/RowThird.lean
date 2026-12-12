module

public import Erdos272.Retention.N7000.TripleCommon

@[expose] public section
namespace JSP233.RowSupply
set_option autoImplicit false

private theorem near_third {m : ℕ} (big : 7≤m) :
    ∃ j, m<6*j ∧ 3*j≤m+3 ∧ Nat.Coprime j m := by
  have aux : ∃ j, 3*j+1=m ∨ 3*j=m+1 ∨
      (¬3∣j ∧ (3*j+3=m ∨ 3*j=m+3)) := by
    by_cases a : m%3=1
    · exact ⟨m/3,by omega⟩
    by_cases b : m%3=2
    · exact ⟨m/3+1,by omega⟩
    by_cases c : 3∣(m/3+1)
    · exact ⟨m/3-1,by omega⟩
    exact ⟨m/3+1,by omega⟩
  obtain ⟨j,h⟩ := aux
  refine ⟨j,by omega,by omega,Nat.coprime_of_dvd ?_⟩
  intro p prime hj hm
  have triple : p∣3*j := dvd_mul_of_dvd_right hj _
  have diff (r : ℕ) (eq : 3*j+r=m ∨ 3*j=m+r) : p∣r := by
    rcases eq with e|e
    · rw [←e] at hm
      exact (Nat.dvd_add_right triple).mp hm
    · rw [e] at triple
      exact (Nat.dvd_add_right hm).mp triple
  rcases h with u|v|⟨miss,eq⟩
  · exact prime.not_dvd_one (diff 1 (.inl u))
  · exact prime.not_dvd_one (diff 1 (.inr v))
  · have eqp := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp (diff 3 eq)
    exact miss (by rwa [eqp.resolve_left prime.ne_one] at hj)

/-- Enough for every prefix at once. The witness differs from one
third of the endpoint index by at most one. -/
theorem third {N c L R d m h : ℕ} (hc : c<L) (_lr : L≤R)
    (room : 3*(R-c)≥2*N) (gap : 6*(L-c)≤R-c)
    (_hd : 0<d) (hs : d≤L-c) (hmR : R<c+m*d) (hmN : c+m*d≤N)
    (half : R+c<2*(c+h*d)) : ∃ j, L≤c+j*d ∧ j≤h ∧ Nat.Coprime j m := by
  have h1 : L-c+c=L := by omega
  have h2 : R-c+c=R := by omega
  have large : 7≤m := by nlinarith only [gap,hs,h2,hmR,_hd]
  obtain ⟨j,low,up,pr⟩ := near_third large
  have mid : m<3*h := by nlinarith only [room,half,hmN,_hd,h2]
  refine ⟨j,?_,by omega,pr⟩
  nlinarith only [hmR,h1,h2,gap,Nat.mul_le_mul_right d low.le]

#print axioms third
end JSP233.RowSupply
