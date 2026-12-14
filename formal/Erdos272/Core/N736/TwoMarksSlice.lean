module

public import Erdos272.Core.N6500.RowUnit

@[expose] public section
namespace JSP233.TwoMarksSieve
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {a s : ℕ} {U T : ℕ → Prop}

/-- The exceptional indices come from a common arithmetic progression. -/
def Short (a s : ℕ) (T : ℕ → Prop) :=
  ∀ i j, T i → T j → i ≤ j → (j-i)*s < a

theorem two_pairs (lo : 12 ≤ a) (gap : Short a 2 T)
    (pick : ∀ i, i+1 < a → ¬T i → ¬T (i+1) → U i ∨ U (i+1)) :
    2≤((Finset.range a).filter U).card := by
  suffices ∃ i j : ℕ, i+1 < j ∧ j+1 < a ∧ ¬T i ∧ ¬T (i+1) ∧ ¬T j ∧ ¬T (j+1) by
    obtain ⟨i,j,b,c,u,v,w,z⟩ := this
    have one (k : ℕ) (h : k+1 < a) (l : ¬T k) (r : ¬T (k+1)) :
        ∃ m∈(Finset.range a).filter U, k ≤ m ∧ m ≤ k+1 := by
      rcases pick k h l r with good | good
      · exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),good⟩,by omega⟩
      · exact ⟨k+1,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h,good⟩,by omega⟩
    obtain ⟨x,hx,px⟩ := one i (by omega) u v
    obtain ⟨y,hy,py⟩ := one j c w z
    exact Finset.one_lt_card.mpr ⟨x,hx,y,hy,by omega⟩
  by_cases early : ∃ i, i≤1 ∧ T i
  · obtain ⟨i,hi,ti⟩ := early
    have late (j) (b : a ≤ j+4) : ¬T j := fun tj => by
      have := gap i j ti tj (by omega)
      omega
    exact ⟨a-4,a-2,by omega,by omega,late _ (by omega),late _ (by omega),
      late _ (by omega),late _ (by omega)⟩
  push Not at early
  by_cases mid : ∃ i, i≤3 ∧ T i
  · obtain ⟨i,hi,ti⟩ := mid
    have late (j) (b : a ≤ j+2) : ¬T j := fun tj => by
      have := gap i j ti tj (by omega)
      omega
    exact ⟨0,a-2,by omega,by omega,early _ (by decide),early _ (by decide),
      late _ (by omega),late _ (by omega)⟩
  push Not at mid
  exact ⟨0,2,by decide,by omega,mid _ (by decide),mid _ (by decide),
    mid _ (by decide),mid _ (by decide)⟩

private theorem few_bad {n w : ℕ} {B : ℕ → Prop} (size : n≤2*w)
    (apart : ∀ i j, B i → B j → i < j → w ≤ j-i) :
    ((Finset.range n).filter B).card≤2 := by
  let A := (Finset.range n).filter B
  have one (v : ℕ) : (A.filter (fun i => v ≤ i ∧ i < v+w)).card≤1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨bi,p⟩ := Finset.mem_filter.mp hi
    obtain ⟨bj,r⟩ := Finset.mem_filter.mp hj
    have b := (Finset.mem_filter.mp bi).2
    have c := (Finset.mem_filter.mp bj).2
    rcases lt_trichotomy i j with h|h|h
    · have := apart i j b c h
      omega
    · exact h
    · have := apart j i c b h
      omega
  have sub : A ⊆ A.filter (fun i => 0 ≤ i ∧ i<0+w) ∪ A.filter (fun i => w ≤ i ∧ i < w+w) := by
    intro i hi
    have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    simp only [Finset.mem_union,Finset.mem_filter,hi,true_and]
    omega
  exact (Finset.card_le_card sub).trans
    ((Finset.card_union_le ..).trans (Nat.add_le_add (one 0) (one w)))

private theorem few_run {n : ℕ} {T : ℕ → Prop} (hn : 6 ≤ n)
    (length : ∀ i j, T i → T j → i ≤ j → j ≤ i+2)
    (cut : n=6 → ∀ i, T i → T (i+1) → T (i+2) → False) :
    ((Finset.range n).filter T).card+4 ≤ n := by
  let A := (Finset.range n).filter T
  change A.card+4 ≤ n
  rcases A.eq_empty_or_nonempty with h|h
  · rw [h, Finset.card_empty]
    omega
  let i := A.min' h
  have ti := (Finset.mem_filter.mp (A.min'_mem h)).2
  have sub : A⊆Finset.Icc i (i+2) := by
    intro j hj
    have ij := A.min'_le j hj
    exact Finset.mem_Icc.mpr ⟨ij,length i j ti (Finset.mem_filter.mp hj).2 ij⟩
  have cap : (Finset.Icc i (i+2)).card=3 := by rw [Nat.card_Icc]; omega
  have b := Finset.card_le_card sub
  by_contra! fail
  have eq := Finset.eq_of_subset_of_card_le sub (by omega)
  have member (j : ℕ) (l : i ≤ j) (r : j ≤ i+2) : T j :=
    (Finset.mem_filter.mp (show j∈A from eq.symm ▸ Finset.mem_Icc.mpr ⟨l,r⟩)).2
  exact cut (by omega) i ti (member _ (by omega) (by omega)) (member _ (by omega) le_rfl)

/-- In one parity class a further odd prime costs at most two sites.
The run costs at most two of six or three of seven. -/
theorem paired {k q : ℕ} {B : ℕ → Prop} (lo : 12 ≤ a) (hi : a≤15)
    (hk : k<2) (step : 3 ≤ s) (q3 : 3 ≤ q) (q5 : s=3 → 5 ≤ q)
    (_odd : s=3 ∨ 5 ≤ s) (gap : Short a s T)
    (edge : a=13 → s=3 → ∀ i, T i → T (i+2) → T (i+4) → False)
    (apart : ∀ i j, B i → B j → i < j → q ≤ j-i)
    (pick : ∀ i, k+2*i < a → ¬T (k+2*i) → ¬B i → U (k+2*i)) :
    2≤((Finset.range a).filter U).card := by
  let n : ℕ := if s=3 ∧ 14 ≤ a then 7 else 6
  have len : 6 ≤ n ∧ 2*n ≤ a ∧ n≤2*q := by
    unfold n
    split
    · have := q5 (by omega)
      omega
    · omega
  let H (i : ℕ) := T (k+2*i)
  have short (i j : ℕ) (u : H i) (v : H j) (le : i ≤ j) : j ≤ i+2 := by
    have b := gap (k+2*i) (k+2*j) u v (by omega)
    have := (Nat.mul_le_mul_left _ step).trans_lt b
    omega
  have cut (h : n=6) (i : ℕ) (u : H i) (v : H (i+1)) (w : H (i+2)) : False := by
    have span := gap (k+2*i) (k+2*(i+2)) u w (by omega)
    rw [show k+2*(i+2)-(k+2*i)=4 by omega] at span
    unfold n at h
    split at h
    · omega
    · apply edge (by omega) (by omega) (k+2*i) u
      · rwa [show k+2*i+2=k+2*(i+1) by omega]
      · rwa [show k+2*i+4=k+2*(i+2) by omega]
  let R := Finset.range n
  let W := R.filter H ∪ R.filter B
  have b := (Finset.card_union_le (R.filter H) (R.filter B)).trans
    (Nat.add_le_add (le_refl _) (few_bad len.2.2 apart))
  have c := few_run len.1 short cut
  have many : 2≤(R \ W).card := by
    have := Finset.le_card_sdiff W R
    have eq : R.card=n := Finset.card_range _
    change W.card≤(R.filter H).card+2 at b
    change (R.filter H).card+4 ≤ n at c
    omega
  have sub : (R \ W).image (fun i => k+2*i) ⊆ (Finset.range a).filter U := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨mem,miss⟩ := Finset.mem_sdiff.mp hi
    have lt := Finset.mem_range.mp mem
    have left : k+2*i < a := by omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr left,pick i left ?_ ?_⟩
    · exact fun bad => miss (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem,bad⟩))
    · exact fun bad => miss (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem,bad⟩))
  have bound := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ (by intro i j h; dsimp at h; omega)] at bound
  exact many.trans bound

end JSP233.TwoMarksSieve
