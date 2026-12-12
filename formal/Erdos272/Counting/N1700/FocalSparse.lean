module

public import Erdos272.Counting.N1800.CosetMarks
public import Erdos272.Foundation.PrivateUnion

@[expose] public section
namespace JSP233.FocalWindow
open StarCompletion APGeometry APCount41 MarkedPairCount20258
open scoped Classical
set_option autoImplicit false

/-- In a family of bounded core depth, orient pairs of intersecting cores by
their right endpoints. A remaining meeting uses an exterior point of at
least one member. Exterior/exterior pairs need only one charge. -/
theorem sparse {A : Finset (Finset ℤ)} {P : Finset ℤ → Finset ℤ} {d : ℤ} {k D B u : ℕ}
    (nonempty : ∀ S∈A,(P S).Nonempty) (step : ∀ S∈A,∃ p,APAt d p (P S))
    (meet : ∀ S∈A,∀ T∈A,(S∩T).Nonempty) (few : ∀ S∈A,(S\P S).card≤k)
    (depth : ∀ t,(A.filter (fun S => t∈P S)).card≤D)
    (cheap : ∀ S∈A,∃ x∈insert (High (P S)) (S\P S),(A.filter (fun T => x∈P T)).card≤B)
    (outer : ∀ x,(A.filter (fun S => x∈S\P S)).card≤u) :
    A.card≤2*(k*D+B)+k*u := by
  classical
  let ext (S : Finset ℤ) := S\P S
  let sites (S : Finset ℤ) := insert (High (P S)) (ext S)
  let rel (S T : Finset ℤ) := (sites S∩P T).Nonempty
  let extra (S T : Finset ℤ) := (ext S∩ext T).Nonempty
  have edges (S : Finset ℤ) (hs : S∈A) : (A.filter (rel S)).card≤k*D+B := by
    have sz : (sites S).card≤k+1 := (Finset.card_insert_le ..).trans (Nat.add_le_add_right (few S hs) 1)
    obtain ⟨x,hx,small⟩ := cheap S hs
    change x∈sites S at hx
    let Y := (sites S).erase x
    have card : Y.card≤k := by
      rw [show Y=(sites S).erase x from rfl,Finset.card_erase_of_mem hx]; omega
    have rest := (hits A Y P (fun t _ => depth t)).trans (Nat.mul_le_mul_right D card)
    apply (Finset.card_le_card ?_).trans ((Finset.card_union_le ..).trans (Nat.add_le_add rest small))
    intro T ht
    obtain ⟨mem,y,hy⟩ := Finset.mem_filter.mp ht
    obtain ⟨ys,yt⟩ := Finset.mem_inter.mp hy
    by_cases eq : y=x
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem,eq ▸ yt⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem,y,Finset.mem_inter.mpr
        ⟨Finset.mem_erase.mpr ⟨eq,ys⟩,yt⟩⟩)
  have doubles (S : Finset ℤ) (hs : S∈A) : (A.filter (extra S)).card≤k*u :=
    (hits A (ext S) ext (fun x _ => outer x)).trans (Nat.mul_le_mul_right u (few S hs))
  have direction (S T : Finset ℤ) (hs : S∈A) (ht : T∈A) (cores : (P S∩P T).Nonempty)
      (le : High (P S)≤High (P T)) : rel S T := by
    obtain ⟨p,ap⟩ := step S hs
    obtain ⟨q,aq⟩ := step T ht
    exact ⟨_,Finset.mem_inter.mpr ⟨Finset.mem_insert_self ..,
      CoreCleanup208.same_step_intersection_high ap aq (nonempty S hs) (nonempty T ht) le cores⟩⟩
  have count := rectangle A A (fun S T => rel S T ∨ extra S T) rel
    (l:=k*D+B+k*u) (r:=k*D+B) (by
      intro S hs T ht
      obtain ⟨x,hx⟩ := meet S hs T ht
      obtain ⟨xs,xt⟩ := Finset.mem_inter.mp hx
      by_cases a : x∈P S <;> by_cases b : x∈P T
      · rcases le_total (High (P S)) (High (P T)) with le|le
        · exact Or.inl (Or.inl (direction S T hs ht ⟨x,Finset.mem_inter.mpr ⟨a,b⟩⟩ le))
        · exact Or.inr (direction T S ht hs ⟨x,Finset.mem_inter.mpr ⟨b,a⟩⟩ le)
      · exact Or.inr ⟨x,Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨xt,b⟩),a⟩⟩
      · exact Or.inl (Or.inl ⟨x,Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨xs,a⟩),b⟩⟩)
      · exact Or.inl (Or.inr ⟨x,Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨xs,a⟩,Finset.mem_sdiff.mpr ⟨xt,b⟩⟩⟩))
    (by
      intro S hs
      rw [Finset.filter_or]
      exact (Finset.card_union_le ..).trans (Nat.add_le_add (edges S hs) (doubles S hs))) edges
  rcases A.eq_empty_or_nonempty with empty|ne
  · simp [empty]
  apply Nat.le_of_mul_le_mul_left (a:=A.card)
  · calc
      _ ≤ _ := count
      _ = _ := by ring
  · exact Finset.card_pos.mpr ne

end JSP233.FocalWindow
