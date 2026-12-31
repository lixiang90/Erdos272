module

public import Erdos272.Graded.N365.GradeSide

@[expose] public section
namespace JSP233.GradeOrbit
open StarCompletion APGeometry IntrinsicTriples208 ActualAPCount208 TripleCodes208
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {d p x y z a b c : ℤ} {S Q B : Finset ℤ}

def extra (f : ℕ) := if f≤1 then 0 else if f=2 then 7 else 27

private theorem two {x y : ℤ} (sub : B⊆({x,y} : Finset ℤ)) (big : 2≤B.card) :
    B={x,y} :=
  Finset.eq_of_subset_of_card_le sub ((Finset.card_insert_le _ _).trans
    (by rw [Finset.card_singleton];omega))

private theorem three {x y z : ℤ} (sub : B⊆({x,y,z} : Finset ℤ)) (big : 2≤B.card) :
    B={x,y} ∨ B={x,z} ∨ B={y,z} ∨ B={x,y,z} := by
  by_cases hz : z∈B
  swap
  · left; apply two _ big
    intro t h
    have := sub h
    simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢
    rcases this with h|h|rfl <;> tauto
  by_cases hy : y∈B
  swap
  · right;left; apply two _ big
    intro t h
    have := sub h
    simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢
    rcases this with h|rfl|h <;> tauto
  by_cases hx : x∈B
  · exact .inr (.inr (.inr (Finset.Subset.antisymm sub (Finset.insert_subset_iff.mpr
      ⟨hx,Finset.insert_subset_iff.mpr ⟨hy,Finset.singleton_subset_iff.mpr hz⟩⟩))))
  right;right;left; apply two _ big
  intro t h
  have := sub h
  simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢
  rcases this with rfl | h <;> tauto

/-- At most 7 or 27 covered triples can use two or more exterior
points in the shortest run, for two or three exterior points respectively. -/
private theorem exceptions (h : (others S d p).card≤3) :
    ∃ V : Finset (Finset ℤ), V.card≤extra (others S d p).card ∧
      ∀ B⊆others S d p,2≤B.card → bucket S d p B⊆V := by
  by_cases low : (others S d p).card≤1
  · exact ⟨∅,Nat.zero_le _,fun _ sub big => False.elim
      (by have := Finset.card_le_card sub;omega)⟩
  by_cases eq : (others S d p).card=2
  · obtain ⟨x,y,ne,e⟩ := Finset.card_eq_two.mp eq
    refine ⟨bucket S d p (others S d p),?_,fun B sub big =>
      ?_⟩
    · rw [eq,e]
      change _≤7
      rcases lt_or_gt_of_ne ne with l|l
      · exact (pair d p S l).trans (by unfold pairFee;split <;> decide)
      rw [Finset.pair_comm]
      exact (pair d p S l).trans (by unfold pairFee;split <;> decide)
    rw [Finset.eq_of_subset_of_card_le sub (by omega)]
  have card : (others S d p).card=3 := by omega
  obtain ⟨x,y,z,xy,yz,eq⟩ := sorted_three card
  let V := bucket S d p {x,y} ∪ bucket S d p {x,z} ∪ bucket S d p {y,z} ∪ bucket S d p {x,y,z}
  have inc : y∈others S d p := by rw [eq];simp
  refine ⟨V,?_,?_⟩
  · rw [card]
    exact (Finset.card_union_le ..).trans ((Nat.add_le_add_right (show
      (bucket S d p {x,y} ∪ bucket S d p {x,z} ∪ bucket S d p {y,z}).card≤
        (bucket S d p {x,y}).card+(bucket S d p {x,z}).card+(bucket S d p {y,z}).card
      from (Finset.card_union_le ..).trans (Nat.add_le_add_right (Finset.card_union_le ..) _)) _).trans
        (combined xy yz inc))
  intro B sub big Q hQ
  rw [eq] at sub
  simp only [V,Finset.mem_union]
  rcases three sub big with rfl|rfl|rfl|rfl <;> tauto

theorem covered (h : (others S d p).card≤3) :
    (Covered S).card≤(Covered (line S d p)).card+
      (others S d p).card*((line S d p).card/2)+extra (others S d p).card := by
  obtain ⟨V,room,use⟩ := exceptions h
  let M := (others S d p).biUnion fun x => bucket S d p {x}
  have count : M.card≤(others S d p).card*((line S d p).card/2) := by
    apply Finset.card_biUnion_le.trans
    simpa using Finset.sum_le_sum (s:=others S d p) (fun x _ => single S d p x)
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

/-- The old intrinsic triangles on the line are retained. -/
theorem recover (h : (others S d p).card≤3) :
    S.card.choose 3+(Pool (line S d p)).card≤(Pool S).card+(line S d p).card.choose 3+
      (others S d p).card*((line S d p).card/2)+extra (others S d p).card := by
  have := covered h
  have all := actual_partition S
  have part := actual_partition (line S d p)
  omega

end
end JSP233.GradeOrbit
