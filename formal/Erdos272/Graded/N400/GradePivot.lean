module

public import Erdos272.Graded.N400.GradeFork

@[expose] public section
namespace JSP233.GradePivot
open StarCompletion FirstSparseCut20258 GradeWindow GradeFork GradeMass
open PrivatePairExistence GradePacking Density41 SparseSmall39
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {N m t : ℕ} {F A : Finset (Finset ℤ)} {c : ℤ} {P T : Finset ℤ}

/-- Double count hits on P other than the root. Even if c is not in
P, deleting any one point gives the same bound. -/
theorem high_overlap (law : Legal (Ground N) F) (sub : A⊆CrookedMembers F)
    (root : ∀ S∈A, c∈S) (size : P.card=t) (len : 3≤t)
    (high : ∀ S∈A, t-1≤(P∩S).card) :
    A.card≤(t-1)*N/(t-2) := by
  obtain ⟨z,hz,out⟩ : ∃ z∈P,c∉P.erase z := by
    by_cases h : c∈P
    · exact ⟨c,h,by simp⟩
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0<P.card by omega)
    exact ⟨z,hz,fun w => h (Finset.mem_erase.mp w).2⟩
  let X := P.erase z
  have cnt (S) (hs : S∈A) : t-2≤(X∩S).card := by
    rw [show X∩S=(P∩S).erase z by ext; simp [X]]
    have := high S hs
    rw [Finset.card_erase_eq_ite]
    split <;> omega
  have cap (x) (hx : x∈X) : (A.filter fun S => x∈S).card≤N :=
    skip law sub root (by rintro rfl; exact out hx)
  apply (Nat.le_div_iff_mul_le (by omega : 0<t-2)).mpr
  calc
    A.card*(t-2) = ∑ _S∈A,(t-2) := by simp
    _ ≤ ∑ S∈A,(X∩S).card := Finset.sum_le_sum cnt
    _ = ∑ x∈X,(A.filter fun S => x∈S).card := by
      have eq (S : Finset ℤ) : X∩S=X.filter fun x => x∈S := by ext; simp
      simp_rw [eq,Finset.card_filter]
      rw [Finset.sum_comm]
    _ ≤ ∑ _x∈X,N := Finset.sum_le_sum cap
    _ = _ := by simp [X,Finset.card_erase_of_mem hz,size]

/-- Simultaneous caps for defect mass, short population and its earlier prefix. -/
structure Caps where
  z : ℕ
  all : ℕ
  early : ℕ

/-- One fixed v needs just one affine bound in the three counts. -/
def payment (W X Y : ℕ) (b : Caps) := W*b.z+X*b.all+(Y-X)*b.early

def Caps.holds (b : Caps) (F : Finset (Finset ℤ)) (m v : ℕ) : Prop :=
  mass F≤b.z ∧ (before F m).card≤b.all ∧ (before F v).card≤b.early

def last (n m t : ℕ) : List Caps :=
  let D := threshold n m t 4
  let L := (t-1)*n/(t-2)
  [⟨peak 1 (t-1) (joint n m t (m-1)),D,D⟩,
   ⟨joint n m t (m-1) (t-1),L,L⟩,
   ⟨PrefixCost.ordinary n m t,n,1⟩]

/-- A short member cuts the shortest transversal in at most t-2 points,
in exactly t-1 points, or every short member contains the transversal.
In the last case only the transversal itself can have size t. -/
theorem last_layer (law : Legal (Ground N) F) (cut : Cut N F m c T)
    (hi : N≤720) (hp : P∈F) (size : P.card=t) (len : 5≤t) (tm : t<m)
    (few : (before F m).card≤threshold N m t 4) (paid : mass F≤PrefixCost.ordinary N m t) :
    ∃ b∈last N m t, b.holds F m (t+1) := by
  let A := before F m
  have inc : A⊆CrookedMembers F := Finset.filter_subset _ _
  have sub : A⊆F := inc.trans (Finset.filter_subset _ _)
  have root (S) (hs : S∈A) : c∈S := by
    obtain ⟨h,sm⟩ := Finset.mem_filter.mp hs
    obtain ⟨hf,crooked⟩ := Finset.mem_filter.mp h
    by_contra miss
    exact (not_le.mpr sm) (cut.minimum S
      (actual_sparse_membership.mpr ⟨hf,crooked,by have := cut.sparse; omega⟩) miss)
  have pair (S) (hs : S∈A) : mass F≤joint N m t (m-1) (P∩S).card := by
    have hit := meets_of_mem law hp (Finset.card_pos.mp (by omega))
    apply split_pair hi law (law.1 _ hp) (law.1 _ (sub hs)) hit
      (meets_of_mem law (sub hs) ⟨c,root S hs⟩) size.le
      (by have := (Finset.mem_filter.mp hs).2; omega) (tm.le.trans (by have := cut.sparse; omega))
    intro x hx
    obtain ⟨V,hv,out,small⟩ := cut.crooked x (law.1 P hp (Finset.mem_inter.mp hx).1)
    have mem := (Finset.mem_filter.mp hv).1
    exact ⟨V,law.1 V mem,out,small,meets_of_mem law mem ((hit V mem).mono Finset.inter_subset_left)⟩
  have sm : before F (t+1)⊆A := by
    intro S hs
    obtain ⟨hs,sz⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨hs,by omega⟩
  have earlier := Finset.card_le_card sm
  by_cases h : ∀ S∈A,t-1≤(P∩S).card
  swap
  · push Not at h
    obtain ⟨S,hs,lt⟩ := h
    have pos := Finset.card_pos.mpr (meets_of_mem law (sub hs) ⟨c,root S hs⟩ P hp)
    exact ⟨_,List.mem_cons_self, (pair S hs).trans (beneath _ pos lt),few,earlier.trans few⟩
  by_cases full : ∀ S∈A,P⊆S
  swap
  · push Not at full
    obtain ⟨S,hs,no⟩ := full
    have lt := Finset.card_lt_card (show P∩S ⊂ P from
      ⟨Finset.inter_subset_left,fun e => no (e.trans Finset.inter_subset_right)⟩)
    have z := pair S hs
    rw [show (P∩S).card=t-1 by have := h S hs; omega] at z
    have many := high_overlap law inc root size (by omega) h
    exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,z,many,earlier.trans many⟩
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<(P.erase c).card by
    rw [Finset.card_erase_eq_ite]; split <;> omega)
  have cap := skip law inc root (Finset.mem_erase.mp hx).1
  rw [Finset.filter_true_of_mem (fun S hs => full S hs (Finset.mem_erase.mp hx).2)] at cap
  refine ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),paid,cap,?_⟩
  apply Finset.card_le_one_iff.mpr
  have eq (S) (hs : S∈before F (t+1)) : P=S :=
    Finset.eq_of_subset_of_card_le (full S (sm hs)) (by have := (Finset.mem_filter.mp hs).2; omega)
  exact fun S V hs hv => (eq S hs).symm.trans (eq V hv)

/-- Use the earliest crowded layer to select weights. When no such
layer exists, the last-layer dichotomy can replace the crude bound. -/
def earlyIndex (m t v : ℕ) (refineLast : Bool) :=
  if refineLast && v=m then t+1 else v

def ordinary (n m t v : ℕ) (hit : Bool) : Caps :=
  ⟨limit n m t v 4 hit, DegreeBudget n (if hit then m else t),
    if hit || v≠t+1 then allowance n m t 4 hit else 0⟩

def choices (n m t v : ℕ) (refineLast : Bool) :=
  if refineLast && v=m then last n m t
  else [ordinary n m t v true,ordinary n m t v false]

theorem select (law : Legal (Ground N) F) (cut : Cut N F m c T) (hi : N≤720)
    (len : 5≤t) (tm : t<m) (least : ∀ S∈F, t≤S.card)
    (mem : ∃ S∈F,S.card=t) (refineLast : Bool) :
    ∃ v, t≤v ∧ v≤m ∧ ∃ b∈choices N m t v refineLast, b.holds F m (earlyIndex m t v refineLast) := by
  obtain ⟨P,hp,size,pref⟩ : ∃ P∈F,P.card=t ∧ (c∈P ∨ before F (t+1)=∅) := by
    by_cases h : (before F (t+1)).Nonempty
    · obtain ⟨S,hs⟩ := h
      obtain ⟨a,small⟩ := Finset.mem_filter.mp hs
      obtain ⟨i,j⟩ := Finset.mem_filter.mp a
      refine ⟨S,i,by have := least S i; omega,.inl ?_⟩
      by_contra out
      have := cut.minimum S (actual_sparse_membership.mpr ⟨i,j,by have := cut.sparse; omega⟩) out
      omega
    obtain ⟨S,i,e⟩ := mem
    exact ⟨S,i,e,.inr (Finset.not_nonempty_iff_eq_empty.mp h)⟩
  obtain ⟨v,tv,vm,earlier,full,total⟩ :=
    witness law cut hi (.inl rfl) (by exact len) tm.le least hp size
  refine ⟨v,tv,vm,?_⟩
  unfold choices earlyIndex
  split
  · rename_i e
    have eq := (Bool.and_eq_true_iff.mp e).2
    have : v=m := of_decide_eq_true eq
    subst v
    rw [limit,ite_eq_left rfl] at total
    apply last_layer law cut hi hp size len tm _ total
    unfold allowance at earlier
    split at earlier
    · exact earlier
    unfold threshold
    omega
  refine ⟨ordinary N m t v (decide (c∈P)),by cases decide (c∈P) <;> simp,total,full,?_⟩
  unfold ordinary
  dsimp only
  split
  · exact earlier
  rename_i no
  simp at no
  rw [no.2,pref.resolve_left no.1,Finset.card_empty]

end JSP233.GradePivot
