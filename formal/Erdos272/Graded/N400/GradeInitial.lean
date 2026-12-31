module

public import Erdos272.Graded.N400.GradePrefix35

@[expose] public section
namespace JSP233.GradeFresh
open StarCompletion PrivatePairExistence IntrinsicTriples208 SparseSmall39
open AnchorCompletion38 TwoTransversals20258
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 32000

variable {N m : ℕ} {F : Finset (Finset ℤ)}

/-- The two transversals may be APs. Use the mixed degree estimate
on their intersection and the two-point rank bound off it. -/
private theorem cover (lo : 2≤N) (top : m+1≤N) (law : Legal (Ground N) F)
    (misses : ∀ x∈Ground N, ∃ Q∈F, x∉Q ∧ Q.card≤m)
    {P : Finset ℤ} (hp : P∈F) (ne : P.Nonempty) :
    (CrookedMembers F).card ≤ ((m-1)*P.card+1)*(N-2) := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨Q,hq,miss,sz⟩ := misses x (law.1 P hp hx)
  have meet := isAP_nonempty (law.2 P hp Q hq (by rintro rfl; exact miss hx))
  let C := CrookedMembers F
  have sub : C⊆F := Finset.filter_subset _ _
  have hits (U) (hu : U∈F) (nz : U.Nonempty) (S) (hs : S∈C) : (S∩U).Nonempty := by
    by_cases eq : S=U
    · rwa [eq,Finset.inter_self]
    exact isAP_nonempty (law.2 S (sub hs) U hu eq)
  have one (z) (hz : z∈P∩Q) : (RootPart C z).card≤m*(N-2) := by
    obtain ⟨T,ht,out,small⟩ := misses z (law.1 P hp (Finset.mem_inter.mp hz).1)
    have d := (MixedOmitter20258.actual_degree law ht out).trans (degreeBudget_mono N small)
    exact d.trans (by have := degreeBudget_closed N m lo top; omega)
  have two (u) (hu : u∈P\Q) (v) (hv : v∈Q\P) :
      (C.filter fun S => u∈S ∧ v∈S).card≤N-2 := by
    let D := C.filter fun S => u∈S ∧ v∈S
    have inc : D⊆F := (Finset.filter_subset _ _).trans sub
    change D.card≤N-2
    by_cases pos : D.Nonempty
    · have diff : u≠v := by rintro rfl; exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_sdiff.mp hv).1
      have h := actual_two_point_crooked_ground_capacity (Ground N) D u v diff pos
        ⟨fun S hs => law.1 S (inc hs),fun S hs T ht => law.2 S (inc hs) T (inc ht)⟩
        (fun S hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2)
        (fun S hs => (Finset.mem_filter.mp hs).2.1) (fun S hs => (Finset.mem_filter.mp hs).2.2)
      rw [ground_card] at h
      omega
    simp [Finset.not_nonempty_iff_eq_empty.mp pos]
  have bound := two_transversals C P Q _ _ (hits P hp ⟨x,hx⟩)
    (hits Q hq (meet.mono Finset.inter_subset_right)) one two
  let i := (P∩Q).card
  have ip : i < P.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.inter_subset_left,fun eq => miss (Finset.mem_inter.mp (eq ▸ hx)).2⟩)
  have pos : 1≤ i := Finset.card_pos.mpr meet
  have a : (P\Q).card+i=P.card := Finset.card_sdiff_add_card_inter P Q
  have b : (Q\P).card+i=Q.card := by
    simpa [i,Finset.inter_comm] using Finset.card_sdiff_add_card_inter Q P
  have cost : i*m+(P\Q).card*(Q\P).card≤(m-1)*P.card+1 := by
    have prod := Nat.mul_le_mul_left (P\Q).card (show (Q\P).card≤m-i by omega)
    have gap := Nat.mul_le_mul_left (i-1) (show 1≤(P\Q).card by omega)
    nlinarith only [prod,gap,a,show m-i+i=m by omega,show m-1+1=m by omega,show i-1+1=i by omega]
  exact bound.trans (by simpa only [Nat.add_mul,Nat.mul_assoc] using Nat.mul_le_mul_right (N-2) cost)

def initial (n : ℕ) := if 348≤n then 6 else if 242≤n then 5 else
  if 158≤n then 4 else if 98≤n then 3 else 2

private def check (a b : ℕ) := (List.range' a b).all fun n =>
  let m := initial n
  decide (((m-1)*(m-1)+1)*(n-2)≤quota n ∧
    CenterFill.fits n n (m-1) (price n) 0 (price n*(((m-1)*m+1)*(n-2))))

private theorem ready (lo : 68≤N) (hi : N≤399) (eq : m=initial N) :
    ((m-1)*(m-1)+1)*(N-2)≤quota N ∧
    CenterFill.fits N N (m-1) (price N) 0 (price N*(((m-1)*m+1)*(N-2))) := by
  subst m
  have usePanel {a b} (l : a≤N) (u : N<a+b) (ok : check a b=true) :=
    of_decide_eq_true (List.all_eq_true.mp ok N (List.mem_range'_1.mpr ⟨l,u⟩))
  by_cases a : N<128
  · exact usePanel (a:=68) (b:=60) lo a (by decide +kernel)
  by_cases b : N<188
  · exact usePanel (a:=128) (b:=60) (by omega) b (by decide +kernel)
  by_cases d : N<248
  · exact usePanel (a:=188) (b:=60) (by omega) d (by decide +kernel)
  by_cases e : N<308
  · exact usePanel (a:=248) (b:=60) (by omega) e (by decide +kernel)
  by_cases f : N<368
  · exact usePanel (a:=308) (b:=60) (by omega) f (by decide +kernel)
  exact usePanel (a:=368) (b:=32) (by omega) (by omega) (by decide +kernel)

/-- In a putative counterexample all members up to the stated size
share a point, including the arithmetic progressions. -/
theorem common (lo : 68≤N) (hi : N≤399) (law : Legal (Ground N) F)
    (bad : B N<F.card) : ∃ x∈Ground N, ∀ S∈F, S.card≤ initial N → x∈S := by
  by_contra! fail
  let m := initial N
  have misses (x) (hx : x∈Ground N) : ∃ Q∈F, x∉Q ∧ Q.card≤m := by
    obtain ⟨Q,hq,sz,miss⟩ := fail x hx
    exact ⟨Q,hq,miss,sz⟩
  have one : (1:ℤ)∈Ground N := (mem_ground ..).mpr ⟨by omega,by omega⟩
  obtain ⟨Q,hq,_,q⟩ := misses 1 one
  obtain ⟨P,hp,least⟩ := Finset.exists_min_image F Finset.card ⟨Q,hq⟩
  have small : P.card≤m := (least Q hq).trans q
  have ne : P.Nonempty := by
    have big : 1<F.card := by unfold B at bad; omega
    obtain ⟨S,hs,diff⟩ := Finset.exists_mem_ne big P
    exact (isAP_nonempty (law.2 S hs P hp diff)).mono Finset.inter_subset_right
  have top : m+1≤N := by unfold m initial; split_ifs <;> omega
  have cap := cover (by omega) top law misses hp ne
  obtain ⟨narrow,full⟩ := ready lo hi (show m=initial N from rfl)
  have step {k : ℕ} (sz : P.card≤k) : (CrookedMembers F).card≤((m-1)*k+1)*(N-2) :=
    cap.trans (Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_left _ sz) le_rfl))
  by_cases short : P.card≤m-1
  · exact (total35 (by omega) hi law bad).not_ge ((Finset.card_le_card
      (Finset.filter_subset _ _)).trans ((step short).trans narrow))
  apply bad.not_ge
  refine CenterFill.upper le_rfl le_rfl (by omega) law full
    (fun {S} hs _ => by have := least S hs; omega) (by unfold price; split <;> omega) ?_
  intro A sub
  have cost := Nat.mul_le_mul_left (price N) ((Finset.card_le_card sub).trans (step small))
  rw [Nat.zero_mul,Nat.add_zero]
  exact cost.trans (Nat.le_add_left _ _)

end
end JSP233.GradeFresh
