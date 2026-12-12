module

public import Erdos272.Counting.N3400.CoverParity

@[expose] public section
namespace JSP233.CoverExterior
open StarCompletion APGeometry APCount41 HarmonicAbel29 DenseDeletion40
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

def Spec (m : ℕ) (z : ℝ) := (m=1 ∧ z=0) ∨ (m=2 ∧ z=1/4) ∨ (m=3 ∧ z=13/36) ∨ (m=4 ∧ z=61/144) ∨ (m=11 ∧ z=85758209/153679680)

theorem Spec.sum {m : ℕ} {z : ℝ} (spec : Spec m z) :
    (∑ d∈Finset.Icc 2 m,(1:ℝ)/(d:ℝ)^2)=z := by
  rcases spec with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · norm_num
  · norm_num
  · rw [show Finset.Icc 2 3 = ({2,3} : Finset ℕ) by decide]
    norm_num
  · rw [show Finset.Icc 2 4 = ({2,3,4} : Finset ℕ) by decide]
    norm_num
  · rw [show Finset.Icc 2 11 = ({2,3,4,5,6,7,8,9,10,11} : Finset ℕ) by decide]
    norm_num

theorem tail (m : ℕ) (z : ℝ) (spec : Spec m z) {N c R : ℕ} {F : Finset (Finset ℤ)}
    {p : ℝ} (gap : p=0 ∨ (m≤3 ∧ p=1/16 ∧ ∀ S∈F, Step S≠4))
    (root : (c:ℤ)∈Ground N) (rn : R≤N) (law : Legal (Ground N) F)
    (ap : ∀ S∈F, IsAP S) (through : ∀ S∈F,(c:ℤ)∈S)
    (steps : ∀ S∈F,m+1≤Step S)
    (ends : ∀ S∈F,Low S≠(c:ℤ) ∧ (R:ℤ)≤High S) :
    (F.card:ℝ)≤(129/200-z-p)*c*((N:ℝ)-R)+(c:ℝ)*(Harmonic (max c 4)-1) := by
  have pos : 1≤c := by have := (mem_ground N _).mp root; omega
  have maps : Set.MapsTo Step F (Finset.Icc (m+1) (max c 4)) := by
    intro S hs
    obtain ⟨_,_,p⟩ := actual_step (ap S hs)
    have le := low_spec (isAP_nonempty (ap S hs))
    have gt := lt_of_le_of_ne (le.2 _ (through S hs)) (ends S hs).1
    have low := (mem_ground N _).mp (law.1 S hs le.1)
    have b := Int.le_of_dvd (sub_pos.mpr gt) (apAt_dvd_sub p le.1 (through S hs))
    exact Finset.mem_Icc.mpr ⟨steps S hs,by omega⟩
  have plain (d : ℕ) (_ : d∈Finset.Icc (m+1) (max c 4)) :
      ((F.filter (fun S => Step S=d)).card:ℝ)≤
      (c:ℝ)*((N:ℝ)-R)*(1/(d:ℝ)^2)+(c:ℝ)*(1/(d:ℝ)) := by
    let G := F.filter (fun S => Step S=d)
    have sub : G⊆F := Finset.filter_subset _ _
    have card := FibreExterior.rectangle (F:=G) (d:=d) root
      ⟨fun S hs => law.1 S (sub hs),fun S hs T ht => law.2 S (sub hs) T (sub ht)⟩
      (fun S hs => through S (sub hs)) (by
        intro S hs
        obtain ⟨_,p,h⟩ := actual_step (ap S (sub hs))
        exact ⟨p,by simpa only [(Finset.mem_filter.mp hs).2] using h⟩)
      (fun S hs => ends S (sub hs))
    have cardR : (G.card:ℝ)≤((c/d:ℕ):ℝ)*((((N-R)/d:ℕ):ℝ)+1) := by exact_mod_cast card
    have b := Nat.cast_div_le (α:=ℝ) (m:=N-R) (n:=d)
    rw [Nat.cast_sub rn] at b
    apply (cardR.trans (mul_le_mul (Nat.cast_div_le (α:=ℝ) (m:=c) (n:=d))
      (add_le_add_left b 1) (by positivity) (by positivity))).trans
    apply le_of_eq
    ring
  have each (d : ℕ) (hd : d∈Finset.Icc (m+1) (max c 4)) :
      ((F.filter (fun S => Step S=d)).card:ℝ) + (if d=4 then p*c*((N:ℝ)-R) else 0)≤
      (c:ℝ)*((N:ℝ)-R)*(1/(d:ℝ)^2)+(c:ℝ)*(1/(d:ℝ)) := by
    by_cases eq : d=4
    swap
    · rw [if_neg eq,add_zero]; exact plain d hd
    subst d
    rw [if_pos rfl]
    rcases gap with rfl|⟨_,rfl,no⟩
    · simpa using plain 4 hd
    · have empty : F.filter (fun S => Step S=4)=∅ := Finset.eq_empty_of_forall_notMem (by
        intro S hs
        exact no S (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp hs).2)
      rw [empty,Finset.card_empty,Nat.cast_zero]
      norm_num
      linarith only [Nat.cast_nonneg (α:=ℝ) c]
  have h := Finset.sum_le_sum each
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',←Nat.cast_sum,←Finset.card_eq_sum_card_fiberwise maps,Finset.sum_add_distrib,
    ←Finset.mul_sum,←Finset.mul_sum] at h
  have pay : (if 4∈Finset.Icc (m+1) (max c 4) then p*c*((N:ℝ)-R) else 0) = p*c*((N:ℝ)-R) := by
    rcases gap with rfl|⟨small,_,_⟩
    · simp
    · rw [if_pos (Finset.mem_Icc.mpr (by omega))]
  rw [pay] at h
  have one : 1≤m := by rcases spec with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  have sub : Finset.Icc (m+1) (max c 4)⊆Finset.Icc 2 (max c 4) := by
    intro i hi
    simp only [Finset.mem_Icc] at hi ⊢
    omega
  have harm : (∑ d∈Finset.Icc (m+1) (max c 4),(1:ℝ)/(d:ℝ))≤Harmonic (max c 4)-1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans_eq
      (APTail208.harmonic_tail_two (by omega : 1≤max c 4))
  have eq : (∑ d∈Finset.Icc 2 m,(1:ℝ)/(d:ℝ)^2)=z := spec.sum
  have parts : Finset.Icc (m+1) (max c 4) = Finset.Icc 2 (max m (max c 4)) \ Finset.Icc 2 m := by
    ext t
    simp only [Finset.mem_Icc,Finset.mem_sdiff]
    omega
  have reciprocal : (∑ d∈Finset.Icc (m+1) (max c 4),(1:ℝ)/(d:ℝ)^2)≤129/200-z := by
    rw [parts]
    have inc := Finset.Icc_subset_Icc_right (a:=2) (le_max_left m (max c 4))
    have add := Finset.sum_sdiff (f:=fun d : ℕ => (1:ℝ)/(d:ℝ)^2) inc
    linarith only [add,eq,EndpointExterior55.reciprocal_square_tail_two (max m (max c 4))]
  have q := mul_le_mul_of_nonneg_left reciprocal
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) c) (sub_nonneg.mpr (show (R:ℝ)≤N by exact_mod_cast rn)))
  linarith only [q,h,mul_le_mul_of_nonneg_left harm (Nat.cast_nonneg (α:=ℝ) c)]

#print axioms tail
end
end JSP233.CoverExterior
