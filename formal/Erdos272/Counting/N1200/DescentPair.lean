module

public import Erdos272.Counting.N1200.DescentTrace
public import Erdos272.Counting.N1600.SpikePair
public import Erdos272.Counting.N4500.PrimitiveSites
public import Erdos272.Counting.N5000.EdgePair

@[expose] public section
namespace JSP233.DescentPair
open SpikeWeight (extra)
open DescentPrice (Kind base peaks uniform)
open PrimitiveWindow (paid_sites disjoint_sites reindex total)
open StarCompletion APGeometry APCount41 EdgeWindow SourceBridge208
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

/-- The points skipped at earlier hits are absent from the private
sites and from the shared trace. Deduct the entire skipped set. -/
theorem pair_mass {N k : ℕ} {A : Finset (Finset ℤ)} {x y : ℤ}
    (legal : Legal (Ground N) A) (xy : x<y) (left : ∀ S∈A,x∈S) (right : ∀ S∈A,y∈S)
    (small : N≤1263) (low : Kind k) {D : Finset ℤ} (inD : D⊆Ground N)
    (skip : ∀ S∈A,Disjoint S D) :
    (∑ S∈A,min k (Defect S))+D.card≤N+base k+extra (y-x).toNat (peaks k) := by
  classical
  have dh : D.card≤N := by simpa only [ground_card] using Finset.card_le_card inD
  by_cases nonempty : A.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp nonempty,Finset.sum_empty]; omega
  obtain ⟨P,hP⟩ := nonempty
  have hx := (mem_ground N x).mp (legal.1 P hP (left P hP))
  have hy := (mem_ground N y).mp (legal.1 P hP (right P hP))
  let g := (y-x).toNat
  have gap : y-x=(g:ℤ) := by unfold g; omega
  have gp : 0<g := by omega
  by_cases two : 1<A.card
  swap
  · have h := Finset.sum_le_sum (s:=A) (fun S _ => min_le_left k (Defect S))
    rw [Finset.sum_const,smul_eq_mul] at h
    have t := Nat.mul_le_mul_right k (show A.card≤1 by omega)
    rcases low with rfl|rfl|rfl <;> norm_num [base] <;> omega
  let W := (Ground N).filter fun z => ∃ S∈A,∃ T∈A,S≠T ∧ z∈S∩T
  have same (S) (hs : S∈A) (T) (ht : T∈A) (ne : S≠T) : S∩T⊆W := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨legal.1 S hs (Finset.mem_inter.mp hz).1,S,hs,T,ht,ne,hz⟩
  have anchor (i : ℤ) (h : ∀ S∈A,i∈S) (S) (hs : S∈A) : i∈S∩W := by
    obtain ⟨T,ht,ne⟩ := Finset.exists_mem_ne two S
    exact Finset.mem_inter.mpr ⟨h S hs,same S hs T ht ne.symm (Finset.mem_inter.mpr ⟨h S hs,h T ht⟩)⟩
  have shared (S) (_ : S∈A) (z) (hz : z∈S∩W) : ∃ T∈A,S≠T ∧ z∈T := by
    obtain ⟨T,ht,U,hu,ne,h⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).2).2
    by_cases eq : S=T
    · exact ⟨U,hu,by rw [eq]; exact ne,(Finset.mem_inter.mp h).2⟩
    exact ⟨T,ht,eq,(Finset.mem_inter.mp h).1⟩
  have disj : Set.Pairwise (↑A) (fun S T => Disjoint (S\W) (T\W)) := by
    intro S hs T ht ne
    apply Finset.disjoint_left.mpr
    intro z hS hT
    exact (Finset.mem_sdiff.mp hS).2 (same S hs T ht ne
      (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hS).1,(Finset.mem_sdiff.mp hT).1⟩))
  have all (S) (hs : S∈A) : S⊆Ground N\D := fun _ hz =>
    Finset.mem_sdiff.mpr ⟨legal.1 S hs hz,Finset.disjoint_left.mp (skip S hs) hz⟩
  have inc : W⊆Ground N\D := by
    intro z hz
    obtain ⟨S,hs,T,_,_,hit⟩ := (Finset.mem_filter.mp hz).2
    exact all S hs (Finset.mem_inter.mp hit).1
  have outside : (∑ S∈A,(S\W).card)+W.card≤(Ground N\D).card := by
    have sub : A.biUnion (fun S => S\W)⊆(Ground N\D)\W := by
      intro z hz
      obtain ⟨S,hs,h⟩ := Finset.mem_biUnion.mp hz
      exact Finset.mem_sdiff.mpr ⟨all S hs (Finset.mem_sdiff.mp h).1,(Finset.mem_sdiff.mp h).2⟩
    rw [←Finset.card_biUnion disj]
    exact (Nat.add_le_add_right (Finset.card_le_card sub) _).trans_eq
      (Finset.card_sdiff_add_card_eq_card inc)
  have whole := (Finset.card_sdiff_add_card_eq_card inD).trans (ground_card N)
  have point (S) (_ : S∈A) :
      min k (Defect S)≤(S\W).card+(if ¬IsAP (S∩W) then k else 0) := by
    by_cases h : IsAP (S∩W)
    · have := AP_card_le_max h Finset.inter_subset_left
      have eq := Finset.card_sdiff_add_card_inter S W
      unfold Defect
      omega
    · rw [ite_eq_left h]; omega
  have cost := Finset.sum_le_sum point
  rw [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,smul_eq_mul] at cost
  have trace := DescentTrace.trace_mass k (by rcases low with rfl|rfl|rfl <;> decide) legal gap gp (anchor x left) (anchor y right) same shared
  have code := uniform low gp (by omega)
  rw [Nat.mul_comm _ k] at cost
  change _ ≤ N+base k+extra g (peaks k)
  omega

#print axioms pair_mass
end
end JSP233.DescentPair
