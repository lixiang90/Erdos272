module

public import Erdos272.Graded.N365.GradeCredit
public import Erdos272.Counting.N8000.DoubleClass
import all Erdos272.Core.N712.GapCoreNear

@[expose] public section
namespace JSP233.GradeMidpoint
open StarCompletion APGeometry APCount41 SourceBridge208 IntrinsicTriples208 GradeOrbit
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {t x y p r s : ℤ} {P S T : Finset ℤ} {E n u : ℕ} {A : Finset (Finset ℤ)}

/-- A middle site and two flanking runs. At least one of the inner sites is absent. -/
def Hole (S : Finset ℤ) (x t r : ℤ) :=
  (∀ i : ℤ, (-r) ≤ i → i ≤ r → ¬ 2 ∣ i → x + i*t ∈ S) ∧
    ∃ i : ℤ, (-r) ≤ i ∧ i ≤ r ∧ x + i*t ∉ S

def Flag (S : Finset ℤ) (x t : ℤ) :=
  x∈S ∧ (∀ z∈S,t∣z-x) ∧ ∃ r : ℤ, 3≤r ∧ ¬2∣r ∧ Hole S x t r

def rare (E : ℕ) (S : Finset ℤ) :=
  ∃ u : ℕ,0<u ∧ (∃ x,Flag S x u) ∧
    ∃ (P : Finset ℤ) (p : ℤ),P⊆S ∧ E≤P.card ∧ APAt (2*(u:ℤ)) p P

private theorem conflict (law : IsAP (S∩T)) (a : x∈S) (b : x∈T)
    (low : 3≤r) (le : r≤s) (i : Hole S x t r) (j : Hole T x t s) (ht : 0<t)
    (odd : ¬2∣r) : False := by
  have both (h : ℤ) (l : -r≤h) (u : h≤r) (o : ¬2∣h) : x+h*t∈S∩T :=
    Finset.mem_inter.mpr ⟨i.1 h l u o,j.1 h (by omega) (by omega) o⟩
  obtain ⟨v,q,ap,_⟩ := (isAP_iff_exists_APAt _).mp law
  have div : v∣t := by
    simpa using apAt_dvd_sub ap (Finset.mem_inter.mpr ⟨a,b⟩)
      (both 1 (by omega) (by omega) (by decide))
  obtain ⟨k,kl,ku,out⟩ := i.2
  apply out
  refine (Finset.mem_inter.mp (apAt_fill ap (both (-r) (by omega) (by omega)
    (by simpa using odd)) (both r (by omega) le_rfl odd)
    (add_le_add_right (mul_le_mul_of_nonneg_right kl ht.le) _)
    (add_le_add_right (mul_le_mul_of_nonneg_right ku ht.le) _) ?_)).1
  rw [add_sub_add_left_eq_sub]
  exact dvd_sub (dvd_mul_of_dvd_right div k) (dvd_mul_of_dvd_right div _)

private theorem unique (law : Legal (Ground n) A) (hs : S∈A) (ht : T∈A)
    (a : Flag S x t) (b : Flag T x t) (pos : 0<t) : S=T := by
  obtain ⟨r,lo,odd,i⟩ := a.2.2
  obtain ⟨s,hi,odd',j⟩ := b.2.2
  by_contra ne
  rcases le_total r s with h|h
  · exact conflict (law.2 _ hs _ ht ne) a.1 b.1 lo h i j pos odd
  exact conflict (law.2 _ ht _ hs (Ne.symm ne)) b.1 a.1 hi h j i pos odd'

private theorem one (law : Legal (Ground n) A) (pos : 0<u)
    (all : ∀ S∈A,∃ x,Flag S x u) : A.card≤(n-1)/u-5 := by
  rcases A.eq_empty_or_nonempty with rfl|ne
  · simp
  choose! f hf using all
  obtain ⟨T,ht,first⟩ := Finset.exists_min_image A f ne
  have lt (S) (hs : S∈A) : ∃ q : ℕ,f S-f T=(u:ℤ)*q ∧ q<(n-1)/u-5 := by
    have dv : (u:ℤ)∣f S-f T := by
      by_cases h : S=T
      · simp [h]
      obtain ⟨z,hz⟩ := isAP_nonempty (law.2 S hs T ht h)
      obtain ⟨a,b⟩ := Finset.mem_inter.mp hz
      simpa using dvd_sub ((hf T ht).2.1 z b) ((hf S hs).2.1 z a)
    obtain ⟨j,eq⟩ := dv
    have low : 0≤j := nonneg_of_mul_nonneg_right
      (by rw [←eq];exact sub_nonneg.mpr (first S hs)) (by omega : 0<(u:ℤ))
    obtain ⟨r,rl,_,h⟩ := (hf T ht).2.2
    obtain ⟨s,sl,_,g⟩ := (hf S hs).2.2
    have L := (mem_ground _ _).mp (law.1 T ht (h.1 (-3) (by omega) (by omega) (by decide)))
    have R := (mem_ground _ _).mp (law.1 S hs (g.1 3 (by omega) (by omega) (by decide)))
    refine ⟨j.toNat,by rwa [Int.toNat_of_nonneg low],?_⟩
    have lim : (u:ℤ)*((j.toNat+6:ℕ):ℤ)+1≤n := by
      push_cast
      rw [Int.toNat_of_nonneg low,mul_add]
      omega
    have b : u*(j.toNat+6)+1≤n := by exact_mod_cast lim
    rw [mul_comm] at b
    have c := (Nat.le_div_iff_mul_le pos).mpr (show (j.toNat+6)*u≤n-1 by omega)
    omega
  choose! g hg using lt
  rw [← Finset.card_range ((n-1)/u-5)]
  refine Finset.card_le_card_of_injOn g (fun S hs => Finset.mem_range.mpr (hg S hs).2) ?_
  intro S hs R hr e
  have b := (hg S hs).1
  rw [e,←(hg R hr).1] at b
  have l : f S=f R := by omega
  exact unique law hs hr (l ▸ hf S hs : Flag S (f R) u) (hf R hr) (by omega)

def budget (n E : ℕ) := sumSide n 5 ((n-1)/(2*(E-1)))

theorem population (law : Legal (Ground n) A) (lo : 2≤E) (all : ∀ S∈A,rare E S) :
    A.card≤budget n E := by
  let D := Finset.Icc 1 ((n-1)/(2*(E-1)))
  let B (u : ℕ) := A.filter fun S => ∃ x,Flag S x u
  have sub : A⊆D.biUnion B := by
    intro S hs
    obtain ⟨u,pos,h,P,p,sub,len,ap⟩ := all S hs
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (by omega : 0<P.card)
    have span := ResidualOccupancy208.actual_single_span (law.1 S hs) sub (apAt_rebase ap hz) hz
      (show (E-1)+1≤P.card by omega)
    refine Finset.mem_biUnion.mpr ⟨u,Finset.mem_Icc.mpr ⟨pos,
      (Nat.le_div_iff_mul_le (by omega : 0<2*(E-1))).mpr ?_⟩,Finset.mem_filter.mpr ⟨hs,h⟩⟩
    rw [show u*(2*(E-1))=2*u*(E-1) by ring]
    have lim : ((2:ℤ)*u)*(E-1:ℕ)<n := by omega
    have c : 2*u*(E-1)<n := by exact_mod_cast lim
    omega
  have eq (j : ℕ) : sumSide n 5 j=∑ t∈Finset.Icc 1 j,((n-1)/t-5) := by
    induction j with
    | zero => simp [sumSide]
    | succ t ih => rw [sumSide,Finset.sum_Icc_succ_top (by omega),ih]
  rw [budget,eq]
  refine (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum ?_))
  intro u hu
  have inc : B u⊆A := Finset.filter_subset _ _
  exact one ⟨fun S h => law.1 S (inc h),fun S h T k => law.2 S (inc h) T (inc k)⟩
    (Finset.mem_Icc.mp hu).1 (fun S h => (Finset.mem_filter.mp h).2)

end
end JSP233.GradeMidpoint
