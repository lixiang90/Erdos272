module

public import Erdos272.Graded.N339.GradeFlanks
import all Erdos272.Graded.N365.GradeOff

@[expose] public section
namespace JSP233.GradeMidpoint
open StarCompletion APGeometry APCount41 SourceBridge208 IntrinsicTriples208 ActualAPCount208 TripleCodes208 GradeOrbit
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {d p x y t r : ℤ} {E : ℕ} {P S Q : Finset ℤ}

/-- Pay for the singleton buckets after removing frequent midpoints.
Outside the half lattice, at least one bucket is empty. -/
def solos (a w f : ℕ) :=
  max ((f-1)*(w/2)) (f*(w-a+(if f≤2 then 1 else 2)))

theorem units (ap : APAt d p P) (inc : P⊆line S d p) (big : E≤P.card)
    (few : (others S d p).card≤3) (no : ¬rare E S) :
    ((others S d p).biUnion fun x => bucket S d p {x}).card≤
      solos P.card (line S d p).card (others S d p).card := by
  by_cases all : ∀ y∈S,d∣2*(y-p)
  · refine Finset.card_biUnion_le.trans (le_trans ?_ (le_max_right ..))
    simpa only [Finset.sum_const,smul_eq_mul] using
      Finset.sum_le_sum (s:=others S d p) fun x hx => short ap inc big hx few all no
  push Not at all
  obtain ⟨y,hy,bad⟩ := all
  have inside : y∈others S d p := Finset.mem_sdiff.mpr ⟨hy,fun h =>
    bad (dvd_mul_of_dvd_right (Finset.mem_filter.mp h).2 2)⟩
  have eq : (others S d p).biUnion (fun x => bucket S d p {x})⊆
      ((others S d p).erase y).biUnion (fun x => bucket S d p {x}) := by
    intro Q hQ
    obtain ⟨x,hx,xq⟩ := Finset.mem_biUnion.mp hQ
    exact Finset.mem_biUnion.mpr ⟨x,Finset.mem_erase.mpr
      ⟨by rintro rfl;exact bad (twice xq),hx⟩,xq⟩
  apply (Finset.card_le_card eq).trans
  refine Finset.card_biUnion_le.trans (le_trans ?_ (le_max_left ..))
  simpa only [Finset.sum_const,smul_eq_mul,Finset.card_erase_of_mem inside] using
    Finset.sum_le_sum (s:=(others S d p).erase y) fun x _ => single S d p x

theorem recover (ap : APAt d p P) (inc : P⊆line S d p) (big : E≤P.card)
    (few : (others S d p).card≤3) (no : ¬rare E S) :
    S.card.choose 3+(Pool (line S d p)).card≤(Pool S).card+(line S d p).card.choose 3+
      solos P.card (line S d p).card (others S d p).card+extra (others S d p).card := by
  have bound : (Covered S).card≤(Covered (line S d p)).card+
      solos P.card (line S d p).card (others S d p).card+extra (others S d p).card := by
    obtain ⟨V,room,use⟩ := GradeOrbit.exceptions few
    let M := (others S d p).biUnion fun x => bucket S d p {x}
    have count := units ap inc big few no
    apply le_trans _ (Nat.add_le_add (Nat.add_le_add le_rfl count) room)
    apply le_trans _ (Nat.add_le_add_right (Finset.card_union_le (Covered (line S d p)) M) V.card)
    apply le_trans _ (Finset.card_union_le ..)
    apply Finset.card_le_card
    intro Q m
    obtain ⟨A⟩ := arc m
    have hf : Q∈bucket S d p (A.sites d p) := Finset.mem_filter.mpr ⟨m,A,rfl⟩
    by_cases two : 2≤(A.sites d p).card
    · exact Finset.mem_union_right _ (use _ A.inside two hf)
    apply Finset.mem_union_left
    by_cases one : (A.sites d p).card=1
    · obtain ⟨x,eq⟩ := Finset.card_eq_one.mp one
      rw [eq] at hf
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨x,A.inside (by rw [eq];simp),hf⟩)
    rw [Finset.card_eq_zero.mp (by omega : (A.sites d p).card=0)] at hf
    exact Finset.mem_union_left _ (base S d p hf)
  have all := actual_partition S
  have part := actual_partition (line S d p)
  omega

end
end JSP233.GradeMidpoint
