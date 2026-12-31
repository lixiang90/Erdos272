module

public import Erdos272.Global.N20258.FirstSparseCut20258

@[expose] public section
namespace JSP233.GradePad
open StarCompletion FirstSparseCut20258 PrivatePairExistence SparseSmall39 Density41
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

/-- The ambient ground can grow without changing the first cut. New points
are missed by T, and any shorter crooked avoider was already sparse. -/
theorem extend {n r m : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    (nr : n≤r) (law : Legal (Ground n) F) (cut : Cut n F m c T) :
    Legal (Ground r) F ∧ Cut r F m c T := by
  have inc : Ground n⊆Ground r := by
    intro x hx
    obtain ⟨l,h⟩ := (mem_ground n x).mp hx
    exact (mem_ground r x).mpr ⟨l,by omega⟩
  have keep {S} (h : S∈SparseCrooked n 12 F) : S∈SparseCrooked r 12 F := by
    obtain ⟨mem,no,len⟩ := actual_sparse_membership.mp h
    exact actual_sparse_membership.mpr ⟨mem,no,len.trans nr⟩
  refine ⟨⟨fun S h => (law.1 S h).trans inc,law.2⟩,inc cut.ground,keep cut.omitter,
    cut.misses,cut.size,?_,?_⟩
  · intro z _
    by_cases inside : z∈Ground n
    · obtain ⟨Q,hQ,miss,sz⟩ := cut.covers z inside
      exact ⟨Q,keep hQ,miss,sz⟩
    exact ⟨T,keep cut.omitter,fun hz => inside (law.1 T (actual_sparse_membership.mp cut.omitter).1 hz),
      cut.size.le⟩
  intro S hs miss
  by_contra! small
  obtain ⟨mem,no,_⟩ := actual_sparse_membership.mp hs
  exact small.not_ge (cut.minimum S (actual_sparse_membership.mpr ⟨mem,no,by have := cut.sparse; omega⟩) miss)

/-- Each triple gives a start, an inclusive end and a block width.
Points outside these runs are singleton blocks. -/
def runs : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => [(407,420,2),(421,444,3),(445,519,5),(520,631,8),
          (632,671,5),(672,686,3),(687,696,2)]
  | 1 => [(407,428,2),(429,468,4),(475,484,2),(507,520,2),
          (521,540,4),(541,582,6),(584,639,8),(640,660,7),
          (664,698,7)]
  | 2 => [(422,469,3),(512,547,2),(548,642,5),(650,697,4)]
  | 3 => [(401,410,2),(411,494,3),(501,512,2),(513,532,4),
          (533,642,5),(644,670,3),(672,695,2)]
  | _ => [(401,420,4),(421,465,9),(466,567,17),(569,646,13),
          (647,676,5),(678,692,3)]

def group (m : ℕ) :=
  if m≤11 then 0 else if m≤15 then 1 else if m≤16 then 2 else if m≤20 then 3 else 4

def endpoints (g n : ℕ) : ℕ × ℕ :=
  match (runs g).find? (fun t => decide (t.1≤n ∧ n≤t.2.1)) with
  | none => (n,n)
  | some (a,_,w) =>
    let l := n-(n-a)%w
    (l,l+w-1)

def left (n m : ℕ) := (endpoints (group m) n).1
def right (n m : ℕ) := (endpoints (group m) n).2

/-- The endpoints also preserve the shorter intervals used in the
independent checks of the earlier cut estimates. -/
theorem cover (m : ℕ) {n b : ℕ} (lo : 400≤n) (hi : n≤b)
    (top : b=499 ∨ b=607 ∨ b=646 ∨ b=661 ∨ b=677 ∨ b=698) :
    n≤right n m ∧ right n m≤b ∧ right (right n m) m=right n m ∧ 400≤left (right n m) m ∧ left (right n m) m≤n := by
  have tab : [0,1,2,3,4].all (fun g => (List.range' 400 299).all (fun i =>
      let r := (endpoints g i).2
      let ends := endpoints g r
      decide (i≤r ∧ r≤698 ∧ ends.2=r ∧ 400≤ends.1 ∧ ends.1 ≤ i ∧ (i≤499 → r≤499) ∧
        (i≤607 → r≤607) ∧ (i≤646 → r≤646) ∧ (i≤661 → r≤661) ∧ (i≤677 → r≤677))))=true := by
    decide +kernel
  have key : group m ∈ [0,1,2,3,4] := by unfold group; split_ifs <;> simp
  have row := List.all_eq_true.mp tab (group m) key
  have h := of_decide_eq_true (List.all_eq_true.mp row n (List.mem_range'_1.mpr ⟨lo,by omega⟩))
  refine ⟨h.1,?_,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩
  unfold right
  omega

end JSP233.GradePad
