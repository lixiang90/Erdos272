module

public import Erdos272.Graded.N400.GradePayment
public import Erdos272.Graded.N400.GradeMass

@[expose] public section
namespace JSP233.GradeMass
open StarCompletion FirstSparseCut20258 PrivatePairExistence SourceBridge208
open GradeWindow Density41
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1400000

/-- Only the parameter in the row price changes. In particular ground
cardinalities, degree bounds and the cost of omissions still use N. -/
def rowIndex (n m : ℕ) :=
  if 400≤n ∧ n≤469 then n-min 41 (21+197/m) else n

structure Price (N m e : ℕ) : Prop where
  hi : N≤720
  width : N≤e+41
  valid : e=N ∨ (N≤469 ∧ ∀ u≤m, u*(N+20)+121≤u*(e+41)+318)

namespace Price
variable {N m e u p : ℕ} {F A : Finset (Finset ℤ)} {c : ℤ} {P Q T : Finset ℤ}

theorem usual (hi : N≤720) : Price N m N := ⟨hi,by omega,.inl rfl⟩

theorem useBase (hi : N≤720) : Price N m (rowIndex N m) := by
  unfold rowIndex
  split
  · rename_i span
    refine ⟨hi,by omega,.inr ⟨span.2,?_⟩⟩
    intro u hu
    have le := Nat.mul_le_mul_left u
      (show N+20≤(N-min 41 (21+197/m)+41)+197/m by omega)
    rw [Nat.mul_add u (_+41)] at le
    have cap := (Nat.mul_le_mul_left (197/m) hu).trans (Nat.div_mul_le_self 197 m)
    rw [Nat.mul_comm (197/m) u] at cap
    omega
  exact usual hi

theorem table (a : Price N m e) (cap : u≤m)
    (law : Legal (Ground N) F) (inc : A⊆F)
    (sub : P⊆Ground N) (meet : ∀ S∈A,(S∩P).Nonempty)
    (len : P.card≤p) (limit : p≤N)
    (secondary : ∀ x∈P,∃ Q⊆Ground N,x∉Q ∧ Q.card≤u ∧ ∀ S∈A,(S∩Q).Nonempty) :
    (∑ S∈A,min 5 (Defect S))+p.choose 2*u ≤ p*(u*(e+41)+318) := by
  induction p, len using Nat.le_induction with
  | base =>
    rcases a.valid with eq|⟨hi,pay⟩
    · rw [eq]
      exact PrefixMass.double law inc a.hi sub meet secondary
    exact (GradeFlow.double law inc hi sub meet secondary).trans (Nat.mul_le_mul_left _ (pay u cap))
  | succ p _ ih =>
    have add := Nat.mul_le_mul_right u ((Nat.le_of_succ_le limit).trans a.width)
    rw [Nat.mul_comm (e+41)] at add
    rw [show (p+1).choose 2=p+p.choose 2 from by simpa using Nat.choose_succ_succ p 1,
      Nat.add_mul,Nat.succ_mul]
    have := ih (by omega)
    omega

theorem root (a : Price N m e) (law : Legal (Ground N) F) (inc : A⊆F)
    (sub : P⊆Ground N) (miss : c∉P) (left : ∀ S∈A,c∈S)
    (meet : ∀ S∈A,(S∩P).Nonempty) (len : P.card≤m) :
    (∑ S∈A,min 5 (Defect S))≤m*(e+41)+318 := by
  rcases a.valid with eq|⟨hi,pay⟩
  · rw [eq]
    exact ShortPanel.sharp_five law inc a.hi sub miss left meet len
  have h := GradeFlow.second law inc hi sub miss len left meet (Finset.empty_subset (Ground N))
    (fun _ _ => Finset.disjoint_empty_right _)
  exact (Nat.le_add_right ..).trans (h.trans (pay m le_rfl))

end Price
end JSP233.GradeMass
