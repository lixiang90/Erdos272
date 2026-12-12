module

public import Erdos272.Retention.N1700.FocalHead
public import Erdos272.Retention.N2100.ExclusiveExterior

@[expose] public section
namespace JSP233.FocalExterior
open StarCompletion APGeometry APCount41 HarmonicAbel29 DenseDeletion40
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

open ExclusiveExterior (Saving)
theorem six : Saving 6 (1/20) := by
  exact ⟨{8,10,12,14,16,18,20,22,24,26},by decide,by norm_num⟩

theorem four : Saving 4 (7/100) := by
  exact ⟨{6,8,10,12,14,16,18},by decide,by norm_num⟩

theorem short {m : ℕ} (h : m≤3) : Saving m (3/25) := by
  refine ⟨{4,6,8,10,12},?_,by norm_num⟩
  intro d hd
  have ok : ∀ d∈({4,6,8,10,12} : Finset ℕ), 3<d ∧ d≤70 ∧ 2∣d := by decide
  exact ⟨h.trans_lt (ok d hd).1,(ok d hd).2⟩

theorem tail (m : ℕ) (z : ℝ) (spec : Spec m z) {N c R : ℕ} {F : Finset (Finset ℤ)}
    {p : ℝ} (gap : p=0 ∨ (Saving m p ∧ ∀ S∈F, ¬2∣Step S))
    (root : (c:ℤ)∈Ground N) (rn : R≤N) (law : Legal (Ground N) F)
    (ap : ∀ S∈F, IsAP S) (through : ∀ S∈F,(c:ℤ)∈S)
    (steps : ∀ S∈F,m+1≤Step S)
    (ends : ∀ S∈F,Low S≠(c:ℤ) ∧ (R:ℤ)≤High S) :
    (F.card:ℝ)≤(129/200-z-p)*c*((N:ℝ)-R)+(c:ℝ)*(Harmonic (max c 70)-1-ExclusiveSquare.rebate z) := by
  have pos : 1≤c := by have := (mem_ground N _).mp root; omega
  have maps : Set.MapsTo Step F (Finset.Icc (m+1) (max c 70)) := by
    intro S hs
    obtain ⟨_,_,p⟩ := actual_step (ap S hs)
    have le := low_spec (isAP_nonempty (ap S hs))
    have gt := lt_of_le_of_ne (le.2 _ (through S hs)) (ends S hs).1
    have low := (mem_ground N _).mp (law.1 S hs le.1)
    have b := Int.le_of_dvd (sub_pos.mpr gt) (apAt_dvd_sub p le.1 (through S hs))
    exact Finset.mem_Icc.mpr ⟨steps S hs,by omega⟩
  have plain (d : ℕ) (_ : d∈Finset.Icc (m+1) (max c 70)) :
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
  have h : (F.card:ℝ)+p*c*((N:ℝ)-R)≤
      c*((N:ℝ)-R)*(∑d∈Finset.Icc (m+1) (max c 70),(1:ℝ)/(d:ℝ)^2)+
        c*(∑d∈Finset.Icc (m+1) (max c 70),(1:ℝ)/(d:ℝ)) := by
    rcases gap with rfl|⟨⟨D,good,save⟩,no⟩
    · have h := Finset.sum_le_sum plain
      rw [←Nat.cast_sum,←Finset.card_eq_sum_card_fiberwise maps,Finset.sum_add_distrib,
        ←Finset.mul_sum,←Finset.mul_sum] at h
      simpa using h
    have inc : D⊆Finset.Icc (m+1) (max c 70) :=
      fun d hd => Finset.mem_Icc.mpr (by have := good d hd; omega)
    have each (d : ℕ) (hd : d∈Finset.Icc (m+1) (max c 70)) :
        ((F.filter (fun S => Step S=d)).card:ℝ) + (if d∈D then (c:ℝ)*((N:ℝ)-R)*(1/(d:ℝ)^2) else 0) ≤
        (c:ℝ)*((N:ℝ)-R)*(1/(d:ℝ)^2)+(c:ℝ)*(1/(d:ℝ)) := by
      split
      · next inside =>
        have empty : F.filter (fun S => Step S=d)=∅ := Finset.eq_empty_of_forall_notMem (by
          intro S hs
          obtain ⟨mem,st⟩ := Finset.mem_filter.mp hs
          exact no S mem (st.symm ▸ (good d inside).2.2))
        rw [empty,Finset.card_empty,Nat.cast_zero,zero_add]
        exact le_add_of_nonneg_right (by positivity)
      · simpa using plain d hd
    have sum := Finset.sum_le_sum each
    have eq : (Finset.Icc (m+1) (max c 70)).filter (fun d => d∈D)=D := by
      ext d; simp only [Finset.mem_filter]; exact and_iff_right_of_imp (fun hd => inc hd)
    rw [Finset.sum_add_distrib,←Finset.sum_filter,eq,←Finset.mul_sum,←Nat.cast_sum,
      ←Finset.card_eq_sum_card_fiberwise maps,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at sum
    have hh := mul_le_mul_of_nonneg_left save
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) c) (sub_nonneg.mpr (show (R:ℝ)≤N by exact_mod_cast rn)))
    linarith only [sum,hh]
  have one : 1≤m := by rcases spec with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  have low : 1+ExclusiveSquare.rebate z≤Harmonic m := by
    rcases spec with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals
      unfold Harmonic
      norm_num [ExclusiveSquare.rebate,Finset.sum_Icc_succ_top]
  have le : m≤max c 70 := by
    rcases spec with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
  have harm : (∑ d∈Finset.Icc (m+1) (max c 70),(1:ℝ)/(d:ℝ))≤
      Harmonic (max c 70)-1-ExclusiveSquare.rebate z := by
    have eq : Finset.Icc (m+1) (max c 70)=Finset.Icc 1 (max c 70) \ Finset.Icc 1 m := by
      ext d; simp only [Finset.mem_Icc,Finset.mem_sdiff]; omega
    rw [eq]
    have add := Finset.sum_sdiff (f:=fun d : ℕ => (1:ℝ)/(d:ℝ))
      (Finset.Icc_subset_Icc_right (a:=1) le)
    unfold Harmonic at low ⊢
    linarith only [add,low]
  have eq : (∑ d∈Finset.Icc 2 m,(1:ℝ)/(d:ℝ)^2)=z := spec.sum
  have parts : Finset.Icc (m+1) (max c 70) = Finset.Icc 2 (max m (max c 70)) \ Finset.Icc 2 m := by
    ext t
    simp only [Finset.mem_Icc,Finset.mem_sdiff]
    omega
  have reciprocal : (∑ d∈Finset.Icc (m+1) (max c 70),(1:ℝ)/(d:ℝ)^2)≤129/200-z := by
    rw [parts]
    have inc := Finset.Icc_subset_Icc_right (a:=2) (le_max_left m (max c 70))
    have add := Finset.sum_sdiff (f:=fun d : ℕ => (1:ℝ)/(d:ℝ)^2) inc
    linarith only [add,eq,EndpointExterior55.reciprocal_square_tail_two (max m (max c 70))]
  have q := mul_le_mul_of_nonneg_left reciprocal
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) c) (sub_nonneg.mpr (show (R:ℝ)≤N by exact_mod_cast rn)))
  linarith only [q,h,mul_le_mul_of_nonneg_left harm (Nat.cast_nonneg (α:=ℝ) c)]

#print axioms tail
end
end JSP233.FocalExterior
