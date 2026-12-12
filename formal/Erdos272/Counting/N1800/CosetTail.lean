module

public import Erdos272.Counting.N2000.SplitMarks

@[expose] public section
namespace JSP233.CosetWindow
open StarCompletion APGeometry APCount41 MarkedPairCount20258
open scoped Classical BigOperators
set_option autoImplicit false

/-- Charge all pairs of overlapping cores to the first row. Marks in J
cannot meet any core and only contribute to the last term. -/
theorem sparse {A : Finset (Finset ℤ)} {P : Finset ℤ → Finset ℤ} {J : Finset ℤ} {k b D u : ℕ}
    (meet : ∀ S∈A,∀ T∈A,(S∩T).Nonempty) (few : ∀ S∈A,(S\P S).card≤k)
    (free : ∀ S∈A,((S\P S)\J).card≤b)
    (avoid : ∀ S∈A,∀ x∈P S,x∉J)
    (depth : ∀ t,(A.filter (fun S => t∈P S)).card≤D)
    (neighbors : ∀ S∈A,(A.filter (fun T => (P S∩P T).Nonempty)).card≤D)
    (outer : ∀ x,(A.filter (fun S => x∈S\P S)).card≤u) :
    A.card≤(2*b+1)*D+k*u := by
  classical
  let ext (S : Finset ℤ) := S\P S
  let edge (S T : Finset ℤ) := ((ext S\J)∩P T).Nonempty
  let shared (S T : Finset ℤ) := (P S∩P T).Nonempty
  let extra (S T : Finset ℤ) := (ext S∩ext T).Nonempty
  have edges (S : Finset ℤ) (hs : S∈A) : (A.filter (edge S)).card≤b*D :=
    (hits A (ext S\J) P (fun t _ => depth t)).trans (Nat.mul_le_mul_right D (free S hs))
  have doubles (S : Finset ℤ) (hs : S∈A) : (A.filter (extra S)).card≤k*u :=
    (hits A (ext S) ext (fun x _ => outer x)).trans (Nat.mul_le_mul_right u (few S hs))
  have count := rectangle A A (fun S T => (shared S T ∨ edge S T) ∨ extra S T) edge
    (l:=D+b*D+k*u) (r:=b*D) (by
      intro S hs T ht
      obtain ⟨x,hx⟩ := meet S hs T ht
      obtain ⟨xs,xt⟩ := Finset.mem_inter.mp hx
      by_cases a : x∈P S <;> by_cases c : x∈P T
      · exact .inl (.inl (.inl ⟨x,Finset.mem_inter.mpr ⟨a,c⟩⟩))
      · exact .inr ⟨x,Finset.mem_inter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨xt,c⟩,avoid S hs x a⟩,a⟩⟩
      · exact .inl (.inl (.inr ⟨x,Finset.mem_inter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨xs,a⟩,avoid T ht x c⟩,c⟩⟩))
      · exact .inl (.inr ⟨x,Finset.mem_inter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨xs,a⟩,Finset.mem_sdiff.mpr ⟨xt,c⟩⟩⟩))
    (by
      intro S hs
      rw [Finset.filter_or,Finset.filter_or]
      exact (Finset.card_union_le ..).trans (Nat.add_le_add
        ((Finset.card_union_le ..).trans (Nat.add_le_add (neighbors S hs) (edges S hs))) (doubles S hs))) edges
  rcases A.eq_empty_or_nonempty with empty|ne
  · simp [empty]
  exact Nat.le_of_mul_le_mul_left (count.trans_eq (by ring)) (Finset.card_pos.mpr ne)

/-- A long core covers more than half of its residue class. -/
def line (n d : ℕ) (z : ℤ) := (Ground n).filter fun x => (d:ℤ)∣x-z

theorem line_card {n d : ℕ} {z : ℤ} (mem : z∈Ground n) :
    (line n d z).card≤(n-1)/d+1 := by
  have span {x} (hx : x∈line n d z) := (mem_ground n x).mp (Finset.mem_filter.mp hx).1
  have inj : Set.InjOn Int.toNat (line n d z : Set ℤ) := by
    intro i hi j hj eq
    have := span hi
    have := span hj
    omega
  rw [←Finset.card_image_of_injOn inj]
  apply APExterior50.actual_residue_interval_card (a:=z.toNat)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    have := span hx
    exact Finset.mem_Icc.mpr (by omega)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    apply Nat.modEq_of_dvd
    have := span hx
    have := (mem_ground n _).mp mem
    rw [Int.toNat_of_nonneg (by omega : 0≤x),Int.toNat_of_nonneg (by omega : 0≤z)]
    exact (Finset.mem_filter.mp hx).2

theorem common {A : Finset (Finset ℤ)} {P : Finset ℤ → Finset ℤ} {a d : ℕ} {Q : Finset ℤ}
    (step : ∀ S∈A,∃ p,APAt (d:ℤ) p (P S)) (large : ∀ S∈A,a+1≤(P S).card)
    (short : Q.card≤2*a) (sub : ∀ S∈A,P S⊆Q) :
    ∃ t,∀ S∈A,t∈P S := by
  classical
  rcases A.eq_empty_or_nonempty with empty|ne
  · exact ⟨0,by simp [empty]⟩
  obtain ⟨S,hs,least⟩ := Finset.exists_min_image A (fun T => High (P T)) ne
  refine ⟨High (P S),?_⟩
  intro T ht
  obtain ⟨p,ap⟩ := step S hs
  obtain ⟨q,aq⟩ := step T ht
  have len := large S hs
  have size := large T ht
  apply CoreCleanup208.same_step_intersection_high ap aq
    (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega)) (least T ht)
  have := Finset.card_le_card (Finset.union_subset (sub S hs) (sub T ht))
  have := Finset.card_union_add_card_inter (P S) (P T)
  exact Finset.card_pos.mp (by omega)

end JSP233.CosetWindow
