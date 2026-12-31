module

public import Erdos272.Graded.N365.GradeTicket

@[expose] public section
namespace JSP233.GradeOrbit
open StarCompletion APGeometry IntrinsicTriples208 ActualAPCount208 TripleCodes208
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {d p x y z a b c : ℤ} {S Q B : Finset ℤ}

variable {E n t : ℕ} {v : ℤ} {A : Finset (Finset ℤ)} {T : Finset ℤ}

private theorem span (sub : S⊆Ground n) (h : Ticket E v S x) (_pos : 0<t)
    (_sg : v=(t:ℤ) ∨ v= -(t:ℤ)) :
    (1≤x ∧ x≤n) ∧ (v=(t:ℤ) → x+t*((E:ℤ)+1)≤n) ∧
      (v= -(t:ℤ) → 1≤x-t*((E:ℤ)+1)) := by
  obtain ⟨k,k2,ke,_,run⟩ := h.2.2
  have endpt := (mem_ground _ _).mp (sub (run ((E:ℤ)+1) (by omega) (by omega)))
  refine ⟨(mem_ground _ _).mp (sub h.1),fun e => by rw [e] at endpt; exact endpt.2,?_⟩
  intro e
  rw [e,neg_mul,←sub_eq_add_neg] at endpt
  exact endpt.1

theorem fit (sub : S⊆Ground n) (h : Ticket E v S x) (pos : 0<t)
    (sg : v=(t:ℤ) ∨ v= -(t:ℤ)) : t≤(n-1)/E := by
  obtain ⟨o,l,r⟩ := span sub h pos sg
  have ep : 0<E := by obtain ⟨k,hk,ke,_⟩ := h.2.2;omega
  apply (Nat.le_div_iff_mul_le ep).mpr
  have lim : (t:ℤ)*((E:ℤ)+1)≤(n:ℤ)-1 := by rcases sg with s|s <;> omega
  rw [mul_add,mul_one] at lim
  have b : t*E+1≤n := by exact_mod_cast (show (t:ℤ)*E+1≤n by omega)
  omega

/-- For one step all marked points in a fixed orientation have one
common residue. There are at most floor((n-1)/t)-E possible sites. -/
theorem per_side (law : Legal (Ground n) A) (pos : 0<t) (sg : v=(t:ℤ) ∨ v= -(t:ℤ))
    (ticks : ∀ S∈A,∃ x,Ticket E v S x) : A.card≤(n-1)/t-E := by
  rcases A.eq_empty_or_nonempty with rfl|ne
  · simp
  choose! f hf using ticks
  obtain ⟨T,ht,first⟩ := Finset.exists_min_image A f ne
  have lt (S) (hs : S∈A) : ∃ q : ℕ,f S-f T=(t:ℤ)*q ∧ q<(n-1)/t-E := by
    have dv : v∣f S-f T := by
      by_cases h : S=T
      · simp [h]
      obtain ⟨z,hz⟩ := isAP_nonempty (law.2 S hs T ht h)
      obtain ⟨a,b⟩ := Finset.mem_inter.mp hz
      simpa using dvd_sub ((hf T ht).2.1 z b) ((hf S hs).2.1 z a)
    have div : (t:ℤ)∣f S-f T := by rcases sg with rfl|rfl <;> simpa using dv
    obtain ⟨j,eq⟩ := div
    have low : 0≤j := nonneg_of_mul_nonneg_right
      (by rw [←eq];exact sub_nonneg.mpr (first S hs)) (by omega : 0<(t:ℤ))
    have L := span (law.1 T ht) (hf T ht) pos sg
    have R := span (law.1 S hs) (hf S hs) pos sg
    refine ⟨j.toNat,by rwa [Int.toNat_of_nonneg low],?_⟩
    have lim : (t:ℤ)*(j.toNat+E+1:ℕ)+1≤n := by
      push_cast
      rw [Int.toNat_of_nonneg low,add_assoc,mul_add]
      rcases sg with s|s <;> omega
    have b : t*(j.toNat+E+1)+1≤n := by exact_mod_cast lim
    rw [mul_comm] at b
    have c := (Nat.le_div_iff_mul_le pos).mpr (show (j.toNat+E+1)*t≤n-1 by omega)
    omega
  choose! g hg using lt
  rw [← Finset.card_range ((n-1)/t-E)]
  refine Finset.card_le_card_of_injOn g (fun S hs => Finset.mem_range.mpr (hg S hs).2) ?_
  intro S hs R hr e
  have b := (hg S hs).1
  rw [e,←(hg R hr).1] at b
  have l : f S=f R := by omega
  exact unique law hs hr (l ▸ hf S hs : Ticket E v S (f R)) (hf R hr)

def sumSide (n E : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => sumSide n E i+((n-1)/(i+1)-E)

def budget (n E : ℕ) := 2*sumSide n E ((n-1)/E)

theorem population (law : Legal (Ground n) A) (all : ∀ S∈A,marked E S) :
    A.card≤budget n E := by
  let D := Finset.Icc 1 ((n-1)/E)
  let H (v : ℤ) := A.filter fun S => ∃ x,Ticket E v S x
  have sub : A⊆D.biUnion (fun t => H (t:ℤ)∪H (-(t:ℤ))) := by
    intro S hs
    obtain ⟨t,pos,x,h|h⟩ := all S hs
    · exact Finset.mem_biUnion.mpr ⟨t,Finset.mem_Icc.mpr ⟨pos,
        fit (law.1 S hs) h pos (.inl rfl)⟩,
        Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs,x,h⟩)⟩
    exact Finset.mem_biUnion.mpr ⟨t,Finset.mem_Icc.mpr ⟨pos,
      fit (law.1 S hs) h pos (.inr rfl)⟩,
      Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs,x,h⟩)⟩
  have bound {t : ℕ} (pos : 0<t) (v : ℤ) (sg : v=(t:ℤ) ∨ v= -(t:ℤ)) :
      (H v).card≤(n-1)/t-E := by
    have inc : H v⊆A := Finset.filter_subset _ _
    exact per_side ⟨fun S h => law.1 S (inc h),
      fun S h T k => law.2 S (inc h) T (inc k)⟩ pos sg (fun _ h => (Finset.mem_filter.mp h).2)
  have eq (u : ℕ) : sumSide n E u=∑ t∈Finset.Icc 1 u,((n-1)/t-E) := by
    induction u with
    | zero => simp [sumSide]
    | succ t ih => rw [sumSide,Finset.sum_Icc_succ_top (by omega),ih]
  rw [budget,eq,Finset.mul_sum]
  refine (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum ?_))
  intro t ht
  have pos := (Finset.mem_Icc.mp ht).1
  rw [two_mul]
  exact (Finset.card_union_le ..).trans (Nat.add_le_add
    (bound pos _ (.inl rfl)) (bound pos _ (.inr rfl)))

end
end JSP233.GradeOrbit
