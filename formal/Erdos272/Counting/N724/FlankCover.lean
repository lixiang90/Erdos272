module

public import Erdos272.Counting.N724.FlankHits
public import Erdos272.Counting.N20258.CoatomLayer20258

@[expose] public section
namespace JSP233.FlankPanel
open StarCompletion SourceBridge208 FirstSparseCut20258
open DescentPrice (Kind)
open Dual1310Window (Cross)
open scoped Classical BigOperators
set_option autoImplicit false
variable (M : Estimate)

/-- A set of at most u points meeting each member costs u first hits.
For the members missing the intersection of two such sets, both second
hits are confined to the disjoint differences. -/
theorem two_hits {N K u B : ℕ} {F A : Finset (Finset ℤ)} {P Q : Finset ℤ}
    (legal : Legal (Ground N) F) (inc : A⊆F) (small : N≤M.ceiling) (k : ℕ) (use : Kind k)
    (low : 2≤K) (lp : P.card≤u) (lq : Q.card≤u) (qs : Q⊆Ground N)
    (meetP : ∀ S∈A,(S∩P).Nonempty) (meetQ : ∀ S∈A,(S∩Q).Nonempty)
    (escape : ∀ x∈P,∃ U⊆Ground N,x∉U ∧ U.card≤u ∧ ∀ S∈A,(S∩U).Nonempty)
    (coef : (P∩Q).card*u+(u-(P∩Q).card)*(u-(P∩Q).card)≤B)
    (tax : u*(K-1)≤B) : (∑ S∈A,min k (Defect S))≤B*(N+bonus M k K) := by
  classical
  let f := fun S => min k (Defect S)
  let W := N+M.fixedPrice k
  let J := P∩Q
  let j := J.card
  have pj : J⊆P := Finset.inter_subset_left
  have qj : J⊆Q := Finset.inter_subset_right
  have lj : j≤u := (Finset.card_le_card pj).trans lp
  let pred := fun S : Finset ℤ => (S∩J).Nonempty
  let D := A.filter fun S => ¬pred S
  have covered : (∑ S∈A.filter pred,f S)≤j*(u*W+M.reserve k) := by
    apply spread (P:=J) (fun _ hs => (Finset.mem_filter.mp hs).2) le_rfl
    intro x hx
    obtain ⟨U,sub,miss,sz,hit⟩ := escape x (pj hx)
    exact M.second legal ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans inc))
      small use sub miss (fun _ hs => (Finset.mem_filter.mp hs).2)
      (fun S hs => hit S (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1) sz
  have away {U : Finset ℤ} (hit : ∀ S∈A,(S∩U).Nonempty) (S) (hs : S∈D) :
      (S∩(U\J)).Nonempty := by
    obtain ⟨h,out⟩ := Finset.mem_filter.mp hs
    obtain ⟨x,hx⟩ := hit S h
    obtain ⟨s,p⟩ := Finset.mem_inter.mp hx
    exact ⟨x,Finset.mem_inter.mpr ⟨s,Finset.mem_sdiff.mpr ⟨p,fun e => out ⟨x,Finset.mem_inter.mpr ⟨s,e⟩⟩⟩⟩⟩
  have rest : (∑ S∈D,f S)≤(u-j)*((u-j)*W+M.reserve k) := by
    apply spread (away meetP) (by rw [Finset.card_sdiff_of_subset pj]; exact Nat.sub_le_sub_right lp _)
    intro x hx
    have miss : x∉Q\J := fun hy => (Finset.mem_sdiff.mp hx).2
      (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hx).1,(Finset.mem_sdiff.mp hy).1⟩)
    exact M.second legal ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans inc))
      small use (Finset.sdiff_subset.trans qs) miss (fun _ hs => (Finset.mem_filter.mp hs).2)
      (fun S hs => away meetQ S (Finset.mem_filter.mp hs).1)
      (by rw [Finset.card_sdiff_of_subset qj]; exact Nat.sub_le_sub_right lq _)
  have cap := Nat.mul_le_mul_right W coef
  change (j*u+(u-j)*(u-j))*W≤_ at cap
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc] at cap
  have lim : u*M.reserve k≤B*((M.reserve k+(K-2))/(K-1)) := by
    apply (Nat.mul_le_mul_left u (roundUp (t:=M.reserve k) low)).trans
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ tax
  have splitTax := congrArg (fun i => i*M.reserve k) (show j+(u-j)=u by omega)
  rw [Nat.add_mul] at splitTax
  rw [Nat.mul_add] at covered rest
  rw [←Finset.sum_filter_add_sum_filter_not A pred f,bonus,←Nat.add_assoc,Nat.mul_add B]
  apply (Nat.add_le_add covered rest).trans
  dsimp only [W] at *
  omega

#print axioms two_hits
end JSP233.FlankPanel
