module

public import Erdos272.Graded.N318.GradeStepped
public import Erdos272.Graded.N318.GradeSlopeStart

@[expose] public section
namespace JSP233.GradeTariff
open StarCompletion GradeBelow APGeometry APCount41 GradeEscape
open GradeRange (chunk)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

variable {N c L R m : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ} {x : ℤ}

open PrivatePairExistence SparseSmall39
open CenterFill (grid)

def amount (n : ℕ) := 685*n/100

private def check (n l : ℕ) :=
  let h := 3*n/4
  decide (h≤pay l ∧
    grid n 4 h 0+6000000*((h-1)*DegreeBudget n l+h*(10*l)+fee n l) ≤
      6000000*(h*(n*(n-1)/2+1+(n-1)/4)+(pay l-h)*amount n))

private theorem bills (lo : 290≤N) (hi : N≤338) :
    GradeSeed.valid N 45 (7*N/10) (amount N) ∧
    ∀ l : ℕ,26≤l → l≤44 → check N l=true := by
  have all : (List.range' 290 49).all (fun n =>
      decide (GradeSeed.valid n 45 (7*n/10) (amount n)) &&
      (List.range' 26 19).all (check n))=true := by
    iterate 24 (apply chunk 2; · as_aux_lemma => decide +kernel)
    decide +kernel
  obtain ⟨high,low⟩ := (Bool.and_eq_true _ _).mp
    (List.all_eq_true.mp all N (List.mem_range'_1.mpr ⟨lo,by omega⟩))
  exact ⟨of_decide_eq_true high,fun l ll lh =>
    List.all_eq_true.mp low l (List.mem_range'_1.mpr ⟨ll,by omega⟩)⟩

/-- A common bound for all the early steps of the density argument. -/
theorem cap (lo : 290≤N) (hi : N≤338) (hx : x∈Ground N) (law : Legal (Ground N) F)
    (bad : B N<F.card) (root : Shared F x (topSize N)) :
    (omitted F x).card<amount N := by
  rcases (omitted F x).eq_empty_or_nonempty with empty|ne
  · rw [empty,Finset.card_empty]
    unfold amount;omega
  obtain ⟨T,ht,least⟩ := Finset.exists_min_image _ Finset.card ne
  obtain ⟨large,small⟩ := bills lo hi
  have short (U) (hu : U∈F) (sm : U.card≤4) : x∈U :=
    small_root lo (by omega) law bad root U hu (by omega)
  by_cases high : 45≤T.card
  · exact long_bound lo (by omega) hx law bad short ht least (by decide) high large
  obtain ⟨cr,out⟩ := Finset.mem_filter.mp ht
  have mem := (Finset.mem_filter.mp cr).1
  have long := GradeSlope.initial lo hi law bad root T mem out
  have ll : 26≤T.card := by unfold GradeSlope.base at long;omega
  obtain ⟨a,b⟩ := of_decide_eq_true (small T.card ll (by omega))
  let A := omitted F x
  have sub : A⊆F := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have sum := gross ll (by omega) (by omega : N≤399)
    (show Legal (Ground N) A from ⟨fun U hu => law.1 _ (sub hu),
      fun U hu V hv => law.2 _ (sub hu) _ (sub hv)⟩)
    (fun _ h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2) least
  refine GradeRing.poolCharge lo (by omega) law bad short mem out le_rfl mem out le_rfl
    sum (by omega : (N+1)/2≤3*N/4) a ?_
  rw [show (∑ i∈Finset.range (4+1),i.choose 2)=10 by decide,Nat.mul_comm T.card 10]
  exact b

end JSP233.GradeTariff
