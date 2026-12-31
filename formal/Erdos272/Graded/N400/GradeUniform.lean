module

public import Erdos272.Graded.N400.GradePetals
public import Erdos272.Graded.N400.GradeBlock

@[expose] public section
namespace JSP233.GradeBlock
open StarCompletion GradeWindow GradeMass GradePacking
open FirstSparseCut20258 PrivatePairExistence SourceBridge208 Density41 SparseSmall39
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000

variable {N m s d : ℕ} {F A : Finset (Finset ℤ)} {c x y : ℤ} {P Q T J K : Finset ℤ}

/-- The loss is twice the triangular correction in the square row bound. -/
def loss (x : ℕ) := (x+1)^2*x

private theorem triangle (x : ℕ) : 2*(x+1).choose 2=(x+1)*x := by
  induction x with
  | zero => decide
  | succ x ih =>
    rw [show (x+1+1).choose 2=(x+1).choose 1+(x+1).choose 2 from Nat.choose_succ_succ (x+1) 1,Nat.choose_one_right]
    nlinarith only [ih]

private theorem row {x b : ℕ} (p : x+1≤b) (q : x+1≤N) :
    2*rows N (x+1) b+loss x ≤ 2*(x+1)*(b*(N+41)+318) := by
  have a : (x+1).choose 2*b≤(x+1)*(b*(N+41)+318) := by
    rw [Nat.choose_two_right]
    have l : (x+1)*(x+1-1)/2≤(x+1)*(N+41) :=
      (Nat.div_le_self ..).trans (Nat.mul_le_mul_left _ (by omega))
    exact (Nat.mul_le_mul_right b l).trans (by nlinarith)
  unfold rows loss
  have e := Nat.sub_add_cancel a
  nlinarith only [e,congrArg (fun t => t*b) (triangle x),
    Nat.mul_le_mul_left ((x+1)*x) p]

private theorem merge {x y : ℕ} (p : 2*(x+y)≤N) :
    loss (x+y)≤loss x+loss y+2*(N+41)*x*y := by
  unfold loss
  nlinarith only [Nat.mul_le_mul_left (x*y) (show 3*(x+y)+4≤2*(N+41) by omega)]

/-- No table of intersection sizes is needed. Write x=k-1, y=j-k-1,
z=s-j-1. The gap in the leading coefficient is xy+(x+y)z+(m-s)z.
The first two terms already pay for combining the three cubic losses. -/
theorem universal {j k : ℕ} (sparse : 2*m≤N) (sm : s≤m)
    (a : 1≤k) (b : k<j) (q : j<s) :
    2*(joint N m j m k+rows N (s-j) (s-j))+loss (s-3) ≤
      2*((s-1)*(m-1)+2)*(N+41)+636*s := by
  let x := k-1
  let y := j-k-1
  let z := s-j-1
  let w := m-s
  have e := row (N:=N) (show x+1≤m by omega) (by omega)
  have f := row (N:=N) (show y+1≤m-k by omega) (by omega)
  have g := row (N:=N) (show z+1≤z+1 from le_rfl) (by omega)
  have l := merge (N:=N) (x:=x) (y:=y) (by omega)
  have r := merge (N:=N) (x:=x+y) (y:=z) (by omega)
  have diff := Nat.zero_le (2*(N+41)*w*z)
  have u : m-k=y+z+w+2 := by omega
  have v : m=x+y+z+w+3 := by omega
  rw [u] at f
  rw [v] at e
  unfold joint
  rw [show s-j=z+1 by omega,show j-k=y+1 by omega,u,show k=x+1 by omega,
    show s-3=x+y+z by omega,show s-1=x+y+z+2 by omega,
    show m-1=x+y+z+w+2 by omega,show s=x+y+z+3 by omega,v]
  nlinarith only [e,f,g,l,r,diff]

/-- Either the defect mass is small or every transversal of A covers
at most m members per point. The members of A may have different sizes. -/
theorem transversals_at {e : ℕ} (rate : Price N m e) (flat : 2*m≤e)
    (law : Legal (Ground N) F) (cut : Cut N F m c T)
    (pos : 1≤m) (sm : s≤m) (sub : A⊆CrookedMembers F) (size : ∀ V∈A,V.card≤s)
    (paid : 2*((s-1)*(m-1)+2)*(e+41)+636*s < 2*mass F+loss (s-3))
    (hit : meets A P) : A.card≤P.card*m := by
  have n := cut.sparse
  have i : A⊆F := sub.trans (Finset.filter_subset _ _)
  apply by_rows hit
  intro z hz
  let C := A.filter fun S => z∈S
  have a : C⊆A := Finset.filter_subset _ _
  have r (V) (v : V∈C) : z∈V := (Finset.mem_filter.mp v).2
  by_contra! many
  change m<C.card at many
  obtain ⟨U,u,V,v,ne⟩ := Finset.one_lt_card.mp (show 1<C.card by omega)
  apply many.not_ge
  apply row_cap (s:=1) law cut (a.trans i) (fun S h => (size S (a h)).trans sm)
    (law.1 U (i (a u)) (r U u)) r _
    ⟨U,u,V,v,ne,Finset.card_pos.mpr ⟨z,Finset.mem_inter.mpr ⟨r _ u,r _ v⟩⟩⟩
  intro S b W w diff p
  have u1 := size S (a b)
  have u2 := size W (a w)
  have lt := proper law (sub (a b)) (sub (a w)) diff
  have cov : Cover N F (S∩W) (rows e (s-(S∩W).card) (s-(S∩W).card)) :=
    shared_at rate ((Nat.sub_le s _).trans sm) law (i (a b)) (i (a w)) ((Finset.card_pos.mp p).mono Finset.inter_subset_left)
      ((Finset.card_pos.mp p).mono Finset.inter_subset_right) (by omega) (by omega) (by omega)
  apply locked_at rate law cut cov
  intro k one small
  have l := universal flat sm one small (lt.trans_le u1)
  omega

theorem transversals (hi : N≤720) (law : Legal (Ground N) F) (cut : Cut N F m c T)
    (pos : 1≤m) (sm : s≤m) (sub : A⊆CrookedMembers F) (size : ∀ V∈A,V.card≤s)
    (paid : 2*((s-1)*(m-1)+2)*(N+41)+636*s < 2*mass F+loss (s-3))
    (hit : meets A P) : A.card≤P.card*m :=
  transversals_at (Price.usual hi) (by have := cut.sparse; omega) law cut pos sm sub size paid hit

def Restriction (N m : ℕ) (F : Finset (Finset ℤ)) : Prop :=
  ∀ s≤m, (if s<m then m else m*m)<(before F (s+1)).card →
    2*mass F+loss (s-3)≤2*((s-1)*(m-1)+2)*(N+41)+636*s

theorem restriction_at {e : ℕ} (rate : Price N m e) (flat : 2*m≤e)
    (law : Legal (Ground N) F) (cut : Cut N F m c T)
    (pos : 1≤m) : Restriction e m F := by
  intro s sm many
  by_contra! paid
  let C := before F (s+1)
  have i : C⊆CrookedMembers F := Finset.filter_subset _ _
  have size (V) (v : V∈C) : V.card≤s := Nat.le_of_lt_succ (Finset.mem_filter.mp v).2
  have bound := fun {P} => transversals_at (P:=P) rate flat law cut pos sm i size paid
  apply many.not_ge
  split
  · rename_i short
    have fixed : meets C {c} := by
      intro V v
      obtain ⟨a,b⟩ := Finset.mem_filter.mp (i v)
      have l := size V v
      have sp : V∈SparseCrooked N 12 F := actual_sparse_membership.mpr
        ⟨a,b,by have := cut.sparse; omega⟩
      have cv : c∈V := by
        by_contra no
        have := cut.minimum V sp no
        omega
      exact ⟨c,Finset.mem_inter.mpr ⟨cv,by simp⟩⟩
    simpa only [Finset.card_singleton,one_mul] using bound fixed
  · have ht := (actual_sparse_membership.mp cut.omitter).1
    have seen := meets_of_mem law ht (Finset.card_pos.mp (by rw [cut.size]; omega))
    have cap := bound (P:=T) (fun V hv => seen V (Finset.mem_filter.mp (i hv)).1)
    rwa [cut.size] at cap

theorem restriction (hi : N≤720) (law : Legal (Ground N) F) (cut : Cut N F m c T)
    (pos : 1≤m) : Restriction N m F :=
  restriction_at (Price.usual hi) (by have := cut.sparse; omega) law cut pos

/-- The same estimate pays for the whole prefix at either final tariff. -/
theorem high_prefix (lo : 647≤N) (hi : N≤696) (law : Legal (Ground N) F)
    (cut : Cut N F m c T) (mid : m=16 ∨ m=18) (paid : (layer m).atN N<mass F) :
    (before F (m+1)).card≤m*m := by
  by_contra! many
  have v := restriction (by omega) law cut (by omega) m le_rfl (by simpa using many)
  rcases mid with rfl|rfl
  · change 2*mass F+2548≤454*(N+41)+10176 at v
    change 160662+228*(N-647)<mass F at paid
    omega
  change 2*mass F+3840≤582*(N+41)+11448 at v
  change 204682+292*(N-647)<mass F at paid
  omega

end JSP233.GradeBlock
