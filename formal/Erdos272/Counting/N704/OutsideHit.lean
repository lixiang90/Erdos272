module

public import Erdos272.Counting.N724.FlankCover

@[expose] public section
namespace JSP233.OutsideHit
open StarCompletion SourceBridge208 FirstSparseCut20258 Density41
open Dual1310Window (Cross)
open FlankPanel (Estimate Caps bonus roundUp two_hits)
open scoped Classical BigOperators
set_option autoImplicit false

/-- When an omitter is shorter than v, use it to cover the root class as
well as the other members. A transversal through the root that misses one
chosen point of this omitter must still meet it in a different point. -/
theorem outside (M : Estimate) {N v : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {V : Finset ℤ}
    (law : Legal (Ground N) F) (small : N≤M.ceiling) (base : 5≤v)
    (cross : Cross N F c v) (mem : V∈F) (ne : V.Nonempty) (out : c∉V) (short : V.card<v) :
    Caps M N F (v-1) ((v-1)+((v-1-1)*(v-1)+1)) := by
  classical
  intro A sub k use
  let D := A.filter fun S => c∉S
  have hit {P S : Finset ℤ} (h : P∈F) (n : P.Nonempty) (s : S∈F) : (S∩P).Nonempty := by
    by_cases eq : S=P
    · simpa [eq] using n
    exact isAP_nonempty (law.2 S s P h eq)
  have root : (∑ S∈A.filter (fun S => c∈S),min k (Defect S)) ≤
      (v-1)*(N+bonus M k (v-1)) := by
    have cap := M.second law ((Finset.filter_subset (fun S => c∈S) A).trans sub)
      small use (law.1 V mem) out (fun _ hs => (Finset.mem_filter.mp hs).2)
      (fun _ hs => hit mem ne (sub (Finset.mem_filter.mp hs).1)) (show V.card≤v-1 by omega)
    apply cap.trans
    rw [bonus,←Nat.add_assoc,Nat.mul_add (v-1) (N+M.fixedPrice k)]
    exact Nat.add_le_add_left ((roundUp (by omega : 2≤v-1)).trans
      (Nat.mul_le_mul_right _ (by omega : v-1-1≤v-1))) _
  have meet {P} (h : P∈F) (pc : c∈P) (S) (hs : S∈D) : (S∩P.erase c).Nonempty := by
    obtain ⟨ha,miss⟩ := Finset.mem_filter.mp hs
    obtain ⟨x,hx⟩ := hit h ⟨c,pc⟩ (sub ha)
    obtain ⟨s,p⟩ := Finset.mem_inter.mp hx
    exact ⟨x,Finset.mem_inter.mpr ⟨s,Finset.mem_erase.mpr ⟨by rintro rfl;exact miss s,p⟩⟩⟩
  obtain ⟨z,hz⟩ := ne
  obtain ⟨Q,hq,qc,no,qv⟩ := cross z (law.1 V mem hz) (by rintro rfl;exact out hz)
  have joint : 1≤(V∩Q.erase c).card := by
    apply Finset.card_pos.mpr
    obtain ⟨x,hx⟩ := hit hq ⟨c,qc⟩ mem
    obtain ⟨p,q⟩ := Finset.mem_inter.mp hx
    exact ⟨x,Finset.mem_inter.mpr ⟨p,Finset.mem_erase.mpr ⟨by rintro rfl;exact out p,q⟩⟩⟩
  have proper : (V∩Q.erase c).card<V.card :=
    Finset.card_lt_card ⟨Finset.inter_subset_left,fun h =>
      no (Finset.mem_erase.mp (Finset.mem_inter.mp (h hz)).2).2⟩
  have rem : (∑ S∈D,min k (Defect S))≤((v-1-1)*(v-1)+1)*(N+bonus M k (v-1)) := by
    apply two_hits M (P:=V) (Q:=Q.erase c) (u:=v-1) law
      ((Finset.filter_subset _ _).trans sub) small k use (by omega) (by omega)
      (by rw [Finset.card_erase_of_mem qc];omega) ((Finset.erase_subset _ _).trans (law.1 _ hq))
      (fun _ hs => hit mem ⟨z,hz⟩ (sub (Finset.mem_filter.mp hs).1)) (meet hq qc)
    · intro x hx
      obtain ⟨U,hu,cu,miss,size⟩ := cross x (law.1 _ mem hx) (by rintro rfl; exact out hx)
      exact ⟨U.erase c,(Finset.erase_subset _ _).trans (law.1 _ hu),
        fun e => miss (Finset.mem_erase.mp e).2,by rw [Finset.card_erase_of_mem cu];omega,meet hu cu⟩
    · exact CrowdedWindow.shape joint (by omega)
    · rw [Nat.mul_comm];omega
  rw [←Finset.sum_filter_add_sum_filter_not A (fun S => c∈S),Nat.add_mul]
  exact Nat.add_le_add root rem

#print axioms outside
end JSP233.OutsideHit
