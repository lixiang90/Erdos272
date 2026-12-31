module

public import Erdos272.Graded.N365.GradeBelowHits
public import Erdos272.Graded.N318.GradeThirdPayment

@[expose] public section
namespace JSP233.GradeTern
open StarCompletion PrivatePairExistence SourceBridge208
open GradeWindow GradeMass GradeBlock FirstSparseCut20258
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {N m p q s : ℕ} {F A : Finset (Finset ℤ)} {x c : ℤ} {P Q V T : Finset ℤ}

noncomputable def three (A : Finset (Finset ℤ)) := ∑ S∈A,min 3 (Defect S)

theorem le_mass (A : Finset (Finset ℤ)) : three A ≤ mass A :=
  Finset.sum_le_sum fun S _ => min_le_min_right _ (by decide : 3≤5)

/-- Use the sharper two-point tariff at every split. -/
def cost (n p q : ℕ) := p*(q*(n+2)+96)-p.choose 2*q

def pairCost (n p q j : ℕ) := cost n (p-j) (q-j)

def simpleCost (n m s : ℕ) :=
  (Finset.Ico 1 s).sup fun j => cost n j m+pairCost n s m j

def denseCost (n m s : ℕ) :=
  (Finset.Ico 2 s).sup fun j => (Finset.Ico 1 j).sup fun k =>
    cost n k m+pairCost n j m k+pairCost n s s j

theorem table (hi : N≤338) (law : Legal (Ground N) F) (sub : A⊆F)
    (inc : P⊆Ground N) (hit : meets A P) (len : P.card≤p) (pn : p≤N)
    (other : ∀ z∈P, ∃ V⊆Ground N,z∉V ∧ V.card≤q ∧ meets A V) :
    three A≤cost N p q := by
  apply Nat.le_sub_of_add_le
  induction p, len using Nat.le_induction with
  | base => exact GradeThird.double law sub (by omega) inc hit other
  | succ p _ ih =>
    have add := Nat.mul_le_mul_right q (show p≤N+2 by omega)
    rw [Nat.mul_comm (N+2)] at add
    rw [show (p+1).choose 2=p+p.choose 2 by simpa using Nat.choose_succ_succ p 1,
      Nat.add_mul,Nat.succ_mul]
    have := ih (by omega)
    omega

theorem split_mass (hi : N≤338) (law : Legal (Ground N) F) (sub : A⊆F)
    (i : P⊆Ground N) (u : Q⊆Ground N) (left : meets A P) (right : meets A Q)
    (ps : P.card≤p) (qs : Q.card≤q) (pn : p≤N) :
    three A ≤ three (A.filter fun S => (S∩(P∩Q)).Nonempty)+pairCost N p q (P∩Q).card := by
  let J := P∩Q
  let D := A.filter fun S => ¬(S∩J).Nonempty
  have away (V) (hit : meets A V) : meets D (V\J) := by
    intro S hs
    obtain ⟨mem,out⟩ := Finset.mem_filter.mp hs
    obtain ⟨z,hz⟩ := hit S mem
    obtain ⟨a,b⟩ := Finset.mem_inter.mp hz
    exact ⟨z,Finset.mem_inter.mpr ⟨a,Finset.mem_sdiff.mpr ⟨b,fun e =>
      out ⟨z,Finset.mem_inter.mpr ⟨a,e⟩⟩⟩⟩⟩
  have bound : three D≤cost N (p-J.card) (q-J.card) := by
    apply table hi law ((Finset.filter_subset _ _).trans sub) (Finset.sdiff_subset.trans i)
      (away P left) ((Finset.card_sdiff_of_subset Finset.inter_subset_left).le.trans
        (Nat.sub_le_sub_right ps _)) (by omega)
    intro z hz
    refine ⟨Q\J,Finset.sdiff_subset.trans u,?_,
      (Finset.card_sdiff_of_subset Finset.inter_subset_right).le.trans
        (Nat.sub_le_sub_right qs _),away Q right⟩
    exact fun h => (Finset.mem_sdiff.mp hz).2
      (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hz).1,(Finset.mem_sdiff.mp h).1⟩)
  unfold three
  rw [←Finset.sum_filter_add_sum_filter_not A (fun S => (S∩(P∩Q)).Nonempty)]
  exact Nat.add_le_add_left bound _

theorem covered (hi : N≤338) (law : Legal (Ground N) F) (cut : Cut N F m c T)
    (pos : 0<m) (sub : A⊆F) (i : P⊆Ground N) (hit : meets A P) :
    three A≤cost N P.card m := by
  apply table hi law sub i hit le_rfl ((Finset.card_le_card i).trans_eq (ground_card _))
  intro z hz
  obtain ⟨V,hv,out,sz,all⟩ := omits law cut pos (i hz)
  exact ⟨V,law.1 _ hv,out,sz,fun S hs => all S (sub hs)⟩

theorem simple (hi : N≤338) (law : Legal (Ground N) F) (cut : Cut N F m c T)
    (hp : P∈F) (ne : P.Nonempty) (len : P.card≤s) (le : s≤m) :
    three F≤simpleCost N m s := by
  obtain ⟨z,hz⟩ := ne
  have pos := Finset.card_pos.mpr (show P.Nonempty from ⟨z,hz⟩)
  obtain ⟨Q,hq,out,sz,all⟩ := omits law cut (by omega) (law.1 _ hp hz)
  have j : (P∩Q).card∈Finset.Ico 1 s := Finset.mem_Ico.mpr
    ⟨Finset.card_pos.mpr (all P hp), lt_of_lt_of_le (Finset.card_lt_card
      ⟨Finset.inter_subset_left,fun h => out (Finset.mem_inter.mp (h hz)).2⟩) len⟩
  have bill := split_mass hi law (Finset.Subset.refl _) (law.1 P hp) (law.1 Q hq)
    (meets_of_mem law hp ⟨z,hz⟩) all len sz (by have := cut.sparse; omega)
  have fix := covered hi law cut (by omega) (P:=P∩Q) (A:=F.filter fun S => (S∩(P∩Q)).Nonempty)
    (Finset.filter_subset _ _) (Finset.inter_subset_left.trans (law.1 P hp))
    (fun _ hs => (Finset.mem_filter.mp hs).2)
  exact (bill.trans (Nat.add_le_add_right fix _)).trans
    (Finset.le_sup (f:=fun j => cost N j m+pairCost N s m j) j)

/-- A large row prevents every intersection in it being locked. Split
first on the pair, then on its intersection and the member breaking it. -/
theorem crowded_mass (hi : N≤338) (law : Legal (Ground N) F) (cut : Cut N F m c T)
    (pos : 0<m) (sm : s≤m) (hit : meets (before F (s+1)) P)
    (many : P.card*m<(before F (s+1)).card) : three F≤denseCost N m s := by
  by_contra over
  let H := before F (s+1)
  have inc : H⊆CrookedMembers F := Finset.filter_subset _ _
  have sub : H⊆F := inc.trans (Finset.filter_subset _ _)
  have size (S) (hs : S∈H) : S.card≤s := Nat.le_of_lt_succ (Finset.mem_filter.mp hs).2
  have mn := cut.sparse
  apply many.not_ge
  apply by_rows hit
  intro z hz
  let D := H.filter fun S => z∈S
  have i : D⊆H := Finset.filter_subset _ _
  have root (S) (hs : S∈D) : z∈S := (Finset.mem_filter.mp hs).2
  by_contra! large
  change m<D.card at large
  obtain ⟨U,hu,W,hw,diff⟩ := Finset.one_lt_card.mp (show 1<D.card by omega)
  apply large.not_ge
  apply row_cap (s:=1) law cut (i.trans sub) (fun S h => (size S (i h)).trans sm)
    (law.1 U (sub (i hu)) (root U hu)) root _
    ⟨U,hu,W,hw,diff,Finset.card_pos.mpr ⟨z,Finset.mem_inter.mpr ⟨root U hu,root W hw⟩⟩⟩
  intro B hb C hc ne _ V hv vl meet
  by_contra fail
  let J := B∩C
  let R := F.filter fun S => (S∩J).Nonempty
  let G := R.filter fun S => (S∩(J∩V)).Nonempty
  have j : J.card<s := (proper law (inc (i hb)) (inc (i hc)) ne).trans_le (size B (i hb))
  have k : (J∩V).card<J.card :=
    Finset.card_lt_card ⟨Finset.inter_subset_left,fun h => fail (h.trans Finset.inter_subset_right)⟩
  have kp : 0<(J∩V).card := Finset.card_pos.mpr meet
  have a := sub (i hb)
  have b := sub (i hc)
  have jr : J⊆Ground N := Finset.inter_subset_left.trans (law.1 _ a)
  have rs : R⊆F := Finset.filter_subset _ _
  have first := split_mass hi law (Finset.Subset.refl _) (law.1 B a) (law.1 C b)
    (meets_of_mem law a ⟨z,root B hb⟩) (meets_of_mem law b ⟨z,root C hc⟩)
    (size B (i hb)) (size C (i hc)) (by omega)
  have second := split_mass hi law rs jr (law.1 V hv)
    (fun _ hs => (Finset.mem_filter.mp hs).2)
    (fun S hs => meets_of_mem law hv (meet.mono Finset.inter_subset_right) S (rs hs))
    le_rfl vl (by omega)
  have third := covered (A:=G) hi law cut pos ((Finset.filter_subset _ _).trans rs)
    (Finset.inter_subset_left.trans jr : J∩V⊆Ground N) (fun _ hs => (Finset.mem_filter.mp hs).2)
  apply over
  refine (first.trans (Nat.add_le_add_right (second.trans (Nat.add_le_add_right third _)) _)).trans ?_
  unfold denseCost
  refine (Finset.le_sup (f:=fun k => cost N k m+pairCost N J.card m k+pairCost N s s J.card)
    (Finset.mem_Ico.mpr ⟨kp,k⟩ : (J∩V).card∈Finset.Ico 1 J.card)).trans ?_
  exact Finset.le_sup (f:=fun j => (Finset.Ico 1 j).sup fun k =>
    cost N k m+pairCost N j m k+pairCost N s s j)
      (Finset.mem_Ico.mpr ⟨by omega,j⟩ : J.card∈Finset.Ico 2 s)

end JSP233.GradeTern
