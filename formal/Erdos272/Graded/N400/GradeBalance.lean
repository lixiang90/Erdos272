module

public import Erdos272.Graded.N400.GradeContact

@[expose] public section
namespace JSP233.GradeContact
open StarCompletion APGeometry APCount41 MarkedPairCount20258
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {k D h L : ℕ} {A : Finset (Finset ℤ)} {P : Finset ℤ → Finset ℤ}

/-- The two multiplicities are from disjoint subfamilies. -/
private theorem product {r s : ℕ} (le : r+s≤h) :
    9*(r*s)≤4*h*r+h*s := by
  have t : 9*(r*s)≤4*(r+s)*r+(r+s)*s := by
    zify
    nlinarith only [sq_nonneg (2*(r:ℤ)-s)]
  exact t.trans (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le))
    (Nat.mul_le_mul_right _ le))

private def population (C : Finset (Finset ℤ)) (p : Finset ℤ → Finset ℤ) (y : ℤ) :=
  (C.filter fun S => y∈p S).card

private theorem capacity {C : Finset (Finset ℤ)} {p : Finset ℤ → Finset ℤ}
    (G : Finset ℤ) (few : ∀ S∈C,(p S).card≤k) :
    ∑ y∈G,population C p y ≤ C.card*k := by
  simp only [population,Finset.card_filter]
  rw [Finset.sum_comm]
  apply (Finset.sum_le_sum (g:=fun _ => k) ?_).trans_eq (by simp)
  intro S hs
  rw [←Finset.card_filter]
  exact (Finset.card_le_card (show G.filter (fun y => y∈p S)⊆p S from
    fun y hy => (Finset.mem_filter.mp hy).2)).trans (few S hs)

private theorem weigh {X B : Finset (Finset ℤ)} {Y : Finset ℤ → Finset ℤ}
    (meet : ∀ S∈X,∀ T∈B,(T∩P S).Nonempty ∨ (Y S∩T).Nonempty)
    (outside : ∀ S∈X,(Y S).card≤k-1) (few : ∀ T∈B,(T\P T).card≤k)
    (contact : ∀ T∈B,(X.filter fun S => (T∩P S).Nonempty).card≤L)
    (depth : ∀ y,population B P y≤D)
    (pair : ∀ y,population X Y y+population B (fun T => T\P T) y≤h) :
    9*(X.card*B.card) ≤ 9*(B.card*L)+(9*D+4*h)*(X.card*(k-1))+h*(B.card*k) := by
  let G := X.biUnion Y
  let f := population X Y
  let g := population B (fun T => T\P T)
  have each (T) (ht : T∈B) :
      X.card ≤ L+∑ y∈G, if y∈T then f y else 0 := by
    rw [←Finset.sum_filter]
    let U := G.filter (fun y => y∈T)
    have sub : X⊆(X.filter fun S => (T∩P S).Nonempty)∪
        U.biUnion (fun y => X.filter fun S => y∈Y S) := by
      intro S hs
      rcases meet S hs T ht with hit|⟨y,hy⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs,hit⟩)
      obtain ⟨a,b⟩ := Finset.mem_inter.mp hy
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y,Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨S,hs,a⟩,b⟩,Finset.mem_filter.mpr ⟨hs,a⟩⟩)
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans
      (Nat.add_le_add (contact T ht) Finset.card_biUnion_le))
  have charge (y : ℤ) (_ : y∈G) :
      9*(∑ T∈B, if y∈T then f y else 0)≤(9*D+4*h)*f y+h*g y := by
    have inc : B.filter (fun T => y∈T)⊆
        (B.filter fun T => y∈P T)∪(B.filter fun T => y∈T\P T) := by
      intro T ht
      obtain ⟨i,t⟩ := Finset.mem_filter.mp ht
      by_cases w : y∈P T
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨i,w⟩)
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨i,Finset.mem_sdiff.mpr ⟨t,w⟩⟩)
    have a : (B.filter fun T => y∈T).card≤D+g y :=
      (Finset.card_le_card inc).trans ((Finset.card_union_le ..).trans (Nat.add_le_add_right (depth y) _))
    have c : 9*(f y*g y)≤4*h*f y+h*g y := product (pair y)
    rw [←Finset.sum_filter,Finset.sum_const,smul_eq_mul]
    apply (Nat.mul_le_mul_left 9 (Nat.mul_le_mul_right (f y) a)).trans
    linarith only [c]
  have bill := Finset.sum_le_sum each
  rw [Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib,Finset.sum_const,
    smul_eq_mul,Finset.sum_comm,Nat.mul_comm B.card X.card] at bill
  have cost := Finset.sum_le_sum charge
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at cost
  apply (Nat.mul_le_mul_left 9 bill).trans
  rw [Nat.mul_add,add_assoc]
  exact Nat.add_le_add_left (cost.trans (Nat.add_le_add
    (Nat.mul_le_mul_left _ (capacity G outside)) (Nat.mul_le_mul_left _ (capacity G few)))) _

/-- Count the incidence of a second common mark only across the
partition. A mark seen often on one side costs less on the other. -/
theorem balanced {L : ℕ}
    (meet : ∀ S∈A,∀ T∈A,(S∩T).Nonempty) (few : ∀ S∈A,(S\P S).card≤k)
    (depth : ∀ t,(A.filter (fun S => t∈P S)).card≤D)
    (outer : ∀ x,(fibre A P x).card≤h)
    (x : ℤ) (eq : (fibre A P x).card=h)
    (cap : ∀ T∈A,((fibre A P x).filter fun S => (T∩P S).Nonempty).card≤L) :
    (9*h-(9*L+k*h))*A.card ≤ (9*h-(9*L+k*h))*(D+h)+h*((k-1)*(9*D+4*h)) := by
  let X := fibre A P x
  let B := A.filter fun T => x∉T
  have sub : B⊆A := Finset.filter_subset _ _
  let Y := fun S => (S\P S).erase x
  have ordinary (y : ℤ) : population B P y≤D :=
    (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans (depth y)
  have joint (y : ℤ) :
      population X Y y+population B (fun T => T\P T) y≤h := by
    let U := X.filter fun S => y∈Y S
    let V := B.filter fun T => y∈T\P T
    have disj : Disjoint U V := Finset.disjoint_left.mpr (fun S a b =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp b).1).2
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp a).1).2).1)
    change U.card+V.card≤h
    rw [←Finset.card_union_of_disjoint disj]
    apply (Finset.card_le_card ?_).trans (outer y)
    intro S hs
    rcases Finset.mem_union.mp hs with a|b
    · obtain ⟨i,j⟩ := Finset.mem_filter.mp a
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp i).1,(Finset.mem_erase.mp j).2⟩
    obtain ⟨i,j⟩ := Finset.mem_filter.mp b
    exact Finset.mem_filter.mpr ⟨sub i,j⟩
  have cost := weigh (L:=L) (k:=k) (by
      intro S hs T ht
      obtain ⟨y,hy⟩ := meet S (Finset.mem_filter.mp hs).1 T (sub ht)
      obtain ⟨ys,yt⟩ := Finset.mem_inter.mp hy
      by_cases yp : y∈P S
      · exact .inl ⟨_,Finset.mem_inter.mpr ⟨yt,yp⟩⟩
      have ne : y≠x := by rintro rfl;exact (Finset.mem_filter.mp ht).2 yt
      exact .inr ⟨_,Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr
        ⟨ne,Finset.mem_sdiff.mpr ⟨ys,yp⟩⟩,yt⟩⟩) (by
      intro S hs
      obtain ⟨m,j⟩ := Finset.mem_filter.mp hs
      rw [show Y S=(S\P S).erase x from rfl,Finset.card_erase_of_mem j]
      exact Nat.sub_le_sub_right (few S m) _)
    (fun T ht => few T (sub ht)) (fun T ht => cap T (sub ht)) ordinary joint
  change X.card=h at eq
  rw [eq] at cost
  have paid : (9*h-(9*L+k*h))*B.card≤h*((k-1)*(9*D+4*h)) := by
    rw [Nat.sub_mul,Nat.sub_le_iff_le_add]
    linarith only [cost]
  have hx : (A.filter fun S => x∈S).card≤D+h := by
    refine (Finset.card_le_card ?_).trans ((Finset.card_union_le _ (fibre A P x)).trans
      (Nat.add_le_add (depth x) (outer x)))
    intro S hs
    obtain ⟨m,j⟩ := Finset.mem_filter.mp hs
    by_cases i : x∈P S
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨m,i⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨m,Finset.mem_sdiff.mpr ⟨j,i⟩⟩)
  have split := Finset.card_filter_add_card_filter_not (s:=A) (fun S => x∈S)
  have le : A.card≤D+h+B.card := split.symm.le.trans (Nat.add_le_add_right hx _)
  exact (Nat.mul_le_mul_left _ le).trans (by rw [Nat.mul_add]; exact Nat.add_le_add_left paid _)

end JSP233.GradeContact
