module

public import Erdos272.Counting.N7000.TripleMass

@[expose] public section
namespace JSP233.RowWindow
open StarCompletion SourceBridge208 FirstSparseCut20258
open TripleWindow (pair_mass width)
open scoped Classical BigOperators
set_option autoImplicit false

private theorem spread {u v : ℕ} {A : Finset (Finset ℤ)} {P : Finset ℤ}
    (meet : ∀ S∈A,(S∩P).Nonempty) (len : P.card≤u) (f : Finset ℤ → ℕ)
    (point : ∀ x∈P,(∑ S∈A.filter (fun S => x∈S),f S)≤v) : (∑ S∈A,f S)≤u*v := by
  have total := FullSurplus65968.weighted_hits A id P f len point
  apply le_trans (le_of_eq (Finset.sum_congr rfl ?_)) total
  intro S hs
  rw [ite_eq_left (show (id S ∩ P).Nonempty from meet S hs)]

/-- Separate the members meeting the intersection J of two small transversals.
Every other member meets both disjoint differences. The total number of
anchor pairs needed is at most j*r+(r-j)^2, where 1 ≤ j < r. -/
theorem mass {N a k m r : ℕ} {A F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    (legal : Legal (Ground N) F) (cut : Cut N F m c T) (sub : A⊆F) (pos : 2≤m)
    (up : m≤r) (small : N≤8000) (short : ∀ S∈A,MaxAPSize S≤a) :
    (∑ S∈A,min k (Defect S))≤(r*r-r+1)*(N+(k-1)*width a) := by
  classical
  let f := fun S => min k (Defect S)
  let W := N+(k-1)*width a
  have paired {C : Finset (Finset ℤ)} {x y : ℤ} (inc : C⊆A)
      (left : ∀ S∈C,x∈S) (right : ∀ S∈C,y∈S) (ne : x≠y) : (∑ S∈C,f S)≤W := by
    have law : Legal (Ground N) C := ⟨fun S hs => legal.1 S (sub (inc hs)),
      fun S hs U hu => legal.2 S (sub (inc hs)) U (sub (inc hu))⟩
    have core (S) (hs : S∈C) := short S (inc hs)
    rcases lt_or_gt_of_ne ne with h|h
    · exact pair_mass law h left right small core
    · exact pair_mass law h right left small core
  have meet {P : Finset ℤ} (hp : P∈F) (ne : P.Nonempty) {S} (hs : S∈A) :
      (S∩P).Nonempty := by
    by_cases eq : S=P
    · simpa [eq] using ne
    exact isAP_nonempty (legal.2 S (sub hs) P hp eq)
  have mem := (Density41.actual_sparse_membership.mp cut.omitter).1
  have nt := Finset.card_pos.mp (show 0<T.card by rw [cut.size]; omega)
  obtain ⟨z,hz⟩ := nt
  obtain ⟨U,hu,uz,size⟩ := cut.crooked z (legal.1 T mem hz)
  have hit := (Finset.mem_filter.mp hu).1
  let J := T∩U
  let j := J.card
  have non : J.Nonempty := isAP_nonempty (legal.2 T mem U hit (by rintro rfl; exact uz hz))
  have jp : 0<j := Finset.card_pos.mpr non
  have tj : J⊆T := Finset.inter_subset_left
  have uj : J⊆U := Finset.inter_subset_right
  have jr : j<r := by
    have lt : j<T.card := Finset.card_lt_card ⟨tj,fun s => uz (uj (s hz))⟩
    rw [cut.size] at lt
    omega
  let pred := fun S : Finset ℤ => (S∩J).Nonempty
  let D := A.filter (fun S => ¬pred S)
  have covered : (∑ S∈A.filter pred,f S)≤j*(r*W) := by
    apply spread (P:=J) (fun _ hs => (Finset.mem_filter.mp hs).2) le_rfl
    intro x hx
    obtain ⟨P,hp,miss,low⟩ := cut.crooked x (legal.1 T mem (tj hx))
    have h := (Finset.mem_filter.mp hp).1
    have ne : P.Nonempty := (isAP_nonempty (legal.2 P h T mem (by rintro rfl; exact miss (tj hx)))).mono
      Finset.inter_subset_left
    apply spread (fun _ hs => meet h ne (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1) (low.trans up)
    intro y hy
    apply paired (x:=x) (y:=y) (fun _ hs => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1).1)
      (fun _ hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2)
      (fun _ hs => (Finset.mem_filter.mp hs).2)
    rintro rfl
    exact miss hy
  have away {P : Finset ℤ} (hp : P∈F) (ne : P.Nonempty) {S} (hs : S∈D) :
      (S∩(P\J)).Nonempty := by
    obtain ⟨h,out⟩ := Finset.mem_filter.mp hs
    obtain ⟨x,hx⟩ := meet hp ne h
    obtain ⟨s,p⟩ := Finset.mem_inter.mp hx
    exact ⟨x,Finset.mem_inter.mpr ⟨s,Finset.mem_sdiff.mpr ⟨p,fun e => out ⟨x,Finset.mem_inter.mpr ⟨s,e⟩⟩⟩⟩⟩
  have rest : (∑ S∈D,f S)≤(r-j)*((r-j)*W) := by
    apply spread (fun _ hs => away mem ⟨z,hz⟩ hs) (by rw [Finset.card_sdiff_of_subset tj,cut.size]; exact Nat.sub_le_sub_right up _)
    intro x hx
    apply spread (fun _ hs => away hit (non.mono uj) (Finset.mem_filter.mp hs).1)
      (by rw [Finset.card_sdiff_of_subset uj]; exact Nat.sub_le_sub_right (size.trans up) _)
    intro y hy
    apply paired (x:=x) (y:=y) (fun _ hs => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1).1)
      (fun _ hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2)
      (fun _ hs => (Finset.mem_filter.mp hs).2)
    rintro rfl
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hx).1,(Finset.mem_sdiff.mp hy).1⟩)
  have bound : j*r+(r-j)*(r-j)≤r*r-r+1 := by
    have eq : j+(r-j)=r := by omega
    have diff : j+(r-j)≤j*(r-j)+1 := by
      have t := Nat.mul_le_mul_left (j-1) (show 1≤r-j by omega)
      have e := congrArg (fun x => x*(r-j)) (show j-1+1=j by omega)
      simp only [Nat.add_mul,Nat.one_mul] at e
      omega
    have e := congrArg (fun x => x*r) eq
    have e' := congrArg (fun x => (r-j)*x) eq
    simp only [Nat.add_mul,Nat.mul_add] at e e'
    rw [Nat.mul_comm (r-j) j] at e'
    omega
  have cap := Nat.mul_le_mul_right W bound
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc] at cap
  rw [←Finset.sum_filter_add_sum_filter_not A pred f]
  exact (Nat.add_le_add covered rest).trans cap

#print axioms mass
end JSP233.RowWindow
