module

public import Erdos272.Graded.N400.GradeUniform
import all Erdos272.Graded.N400.GradeUniform

@[expose] public section
namespace JSP233.GradeBlock
open StarCompletion GradeWindow GradeMass GradePacking
open FirstSparseCut20258 PrivatePairExistence SourceBridge208 Density41 SparseSmall39
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {N m s : ℕ} {F A : Finset (Finset ℤ)} {c : ℤ} {P Q T : Finset ℤ}

/-- Removing the common root leaves two transversals of size at most s-1.
The two-point capacity supplies a secondary transversal of the same size. -/
private theorem clear_root_at {e : ℕ} (rate : Price N m e) (law : Legal (Ground N) F) (cut : Cut N F m c T)
    (lo : 4≤s) (sm : s<m) (sub : A⊆CrookedMembers F) (root : ∀ S∈A,c∈S)
    (size : ∀ S∈A,S.card≤s) (many : N<A.card) (hp : P∈A) (hq : Q∈A) :
    mass F≤rows e 1 m+joint e (s-1) (s-1) (s-1) ((P∩Q).card-1) := by
  have sparse := cut.sparse
  have inc := sub.trans (show CrookedMembers F⊆F from Finset.filter_subset _ _)
  let D := Avoiders F c
  have subD : D⊆F := Finset.filter_subset _ _
  have leg : Legal (Ground N) D :=
    ⟨fun S h => law.1 S (subD h),fun S h V v => law.2 S (subD h) V (subD v)⟩
  have hit (V) (hv : V∈A) : meets D (V.erase c) := by
    intro S hs
    obtain ⟨y,hy⟩ := meets_of_mem law (inc hv) ⟨c,root V hv⟩ S (subD hs)
    obtain ⟨i,j⟩ := Finset.mem_inter.mp hy
    exact ⟨y,Finset.mem_inter.mpr ⟨i,Finset.mem_erase.mpr
      ⟨by rintro rfl; exact (Finset.mem_filter.mp hs).2 i,j⟩⟩⟩
  have er (V) (hv : V∈A) : V.erase c⊆Ground N := (Finset.erase_subset ..).trans (law.1 V (inc hv))
  have small (V) (hv : V∈A) : (V.erase c).card≤s-1 := by
    rw [Finset.card_erase_of_mem (root V hv)]
    exact Nat.sub_le_sub_right (size V hv) _
  have paid : mass F≤rows e 1 m+mass D := by
    let f := fun S => min 5 (Defect S)
    have ht := (actual_sparse_membership.mp cut.omitter).1
    have cost := rate.root law (Finset.filter_subset (fun S => c∈S) F)
      (law.1 _ ht) cut.misses (fun _ hs => (Finset.mem_filter.mp hs).2)
      (fun _ hs => meets_of_mem law ht (Finset.card_pos.mp (by rw [cut.size]; omega)) _
        (Finset.mem_filter.mp hs).1) cut.size.le
    change (∑ S∈F,f S)≤_
    rw [←Finset.sum_filter_add_sum_filter_not F (fun S => c∈S) f]
    apply Nat.add_le_add _ le_rfl
    simpa only [rows, Nat.choose_eq_zero_of_lt (by decide : 1<2),Nat.zero_mul,Nat.one_mul,
      Nat.sub_zero] using cost
  refine paid.trans (Nat.add_le_add le_rfl ?_)
  have eq : (P.erase c∩Q.erase c).card=(P∩Q).card-1 := by
    rw [show P.erase c∩Q.erase c=(P∩Q).erase c by ext; simp; tauto,
      Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨root P hp,root Q hq⟩)]
  rw [←eq]
  apply rate.split (Nat.le_trans (Nat.sub_le s 1) sm.le) (Nat.le_trans (Nat.sub_le s 1) sm.le) leg (er P hp) (er Q hq) (hit P hp) (hit Q hq)
    (small P hp) (small Q hq) (by omega)
  intro z hz
  obtain ⟨V,hv,out⟩ : ∃ V∈A,z∉V := by
    by_contra! no
    have h := skip law sub root (Finset.mem_erase.mp (Finset.mem_inter.mp hz).1).1
    rw [Finset.filter_true_of_mem no] at h
    omega
  exact ⟨_,er V hv,fun e => out (Finset.mem_erase.mp e).2,small V hv,hit V hv⟩

private theorem clear_root (hi : N≤720) (law : Legal (Ground N) F) (cut : Cut N F m c T)
    (lo : 4≤s) (sm : s<m) (sub : A⊆CrookedMembers F) (root : ∀ S∈A,c∈S)
    (size : ∀ S∈A,S.card≤s) (many : N<A.card) (hp : P∈A) (hq : Q∈A) :
    mass F≤rows N 1 m+joint N (s-1) (s-1) (s-1) ((P∩Q).card-1) :=
  clear_root_at (Price.usual hi) law cut lo sm sub root size many hp hq

/-- Relative to the previous bound, the saving is (s-2)(m-s)
times N+41. The remaining product xy pays for merging the two losses. -/
private theorem saving {k : ℕ} (sparse : 2*m≤N) (sm : s<m) (pos : 1≤k) (small : k<s-1) :
    2*(rows N 1 m+joint N (s-1) (s-1) (s-1) k)+loss (s-3)+
      2*(s-2)*(m-s)*(N+41)≤2*((s-1)*(m-1)+2)*(N+41)+636*s := by
  let x := k-1
  let y := s-1-k-1
  let w := m-s
  have root := row (N:=N) (x:=0) (show 0+1≤m by omega) (by omega)
  have a := row (N:=N) (show x+1≤x+y+2 by omega) (by omega)
  have b := row (N:=N) (show y+1≤y+1 from le_rfl) (by omega)
  have e := merge (N:=N) (x:=x) (y:=y) (by omega)
  have eq : m=x+y+w+3 := by omega
  rw [eq] at root
  unfold joint
  rw [show s-1-k=y+1 by omega,show k=x+1 by omega,show s-1=x+y+2 by omega,
    show s-3=x+y by omega,show s-2=x+y+1 by omega,show m-s=w by omega,
    show m-1=x+y+w+2 by omega,eq,show s=x+y+3 by omega]
  rw [show loss 0=0 by decide] at root
  nlinarith only [root,a,b,e]

def DensePrefix (N m : ℕ) (F : Finset (Finset ℤ)) : Prop :=
  ∀ s,4≤s → s<m → N<(before F (s+1)).card →
    2*mass F+loss (s-3)+2*(s-2)*(m-s)*(N+41)≤2*((s-1)*(m-1)+2)*(N+41)+636*s

theorem dense_prefix_at {e : ℕ} (rate : Price N m e) (flat : 2*m≤e)
    (law : Legal (Ground N) F)
    (cut : Cut N F m c T) :
  ∀ s,4≤s → s<m → N<(before F (s+1)).card →
    2*mass F+loss (s-3)+2*(s-2)*(m-s)*(e+41)≤2*((s-1)*(m-1)+2)*(e+41)+636*s := by
  intro s lo sm many
  have sparse := cut.sparse
  let C := before F (s+1)
  have i : C⊆CrookedMembers F := Finset.filter_subset _ _
  have size (V) (v : V∈C) : V.card≤s := Nat.le_of_lt_succ (Finset.mem_filter.mp v).2
  have root (V) (v : V∈C) : c∈V := by
    obtain ⟨a,b⟩ := Finset.mem_filter.mp (i v)
    have l := size V v
    by_contra no
    have := cut.minimum V (actual_sparse_membership.mpr ⟨a,b,by omega⟩) no
    omega
  obtain ⟨P,hp,Q,hq,two,u,_⟩ := GradeRank.pair lo law i size many (by omega)
  have z := clear_root_at rate law cut lo sm i root size many hp hq
  have pay := saving (k:=(P∩Q).card-1) flat sm (by omega) (by omega)
  exact (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 z) le_rfl) le_rfl).trans pay

theorem dense_prefix (hi : N≤720) (law : Legal (Ground N) F)
    (cut : Cut N F m c T) : DensePrefix N m F :=
  dense_prefix_at (Price.usual hi) (by have := cut.sparse; omega) law cut

end JSP233.GradeBlock
