module

public import Erdos272.Counting.N775.OffsetLine

@[expose] public section
namespace JSP233.OffsetLine
open StarCompletion APGeometry APCount41 SourceBridge208 FarCapacity112 IntrinsicTriples208
open DoubleWindow (single)
open scoped Classical BigOperators
set_option autoImplicit false

def natural (t : ℕ) := t*(t-2)/2

theorem increases : Monotone natural :=
  fun _ _ le => Nat.div_le_div_right (Nat.mul_le_mul le (Nat.sub_le_sub_right le _))

def special (l : ℕ) (S : Finset ℤ) :=
  l≤S.card ∧ Defect S=1 ∧ (Pool S).card<natural (MaxAPSize S)

def accumulated (n a : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => accumulated n a d+cost a ((n-1)/(d+1)+1)

def budget (n l : ℕ) := accumulated n (l-2) ((n-1)/(l-2))

private theorem sum_eq (n a D : ℕ) :
    accumulated n a D=∑ d∈Finset.Icc 1 D,cost a ((n-1)/d+1) := by
  induction D with
  | zero => simp [accumulated]
  | succ d ih => rw [accumulated,Finset.sum_Icc_succ_top (by omega),ih]

/-- A singleton defect with too few intrinsic triples has its extra point
on the same residue class as every chosen maximum core. -/
theorem population {n l : ℕ} {A : Finset (Finset ℤ)} (law : Legal (Ground n) A)
    (lo : 3≤l) (low : ∀ S∈A,special l S) : A.card≤budget n l := by
  classical
  let a := l-2
  have pos : 0<a := by omega
  have large (S) (hs : S∈A) : a+1≤MaxAPSize S := by
    obtain ⟨len,one,_⟩ := low S hs
    unfold Defect at one
    omega
  have legal : Legal (Ground n) A := ⟨fun S hs => law.1 S hs,fun S hs T ht => law.2 S hs T ht⟩
  obtain ⟨P,step,chosen⟩ := FarJoint112.exists_maximum_core_selection
    (F:=A) (fun S hs => Finset.card_pos.mp (by have := large S hs; have := maxAPSize_le_card S; omega))
  have card (S : Finset ℤ) (hs : S∈A) : (P S).card=MaxAPSize S := by
    have h := (chosen S hs).1
    exact le_antisymm (AP_card_le_max h.2.1 h.1) (Finset.sup_le (fun R hr =>
      h.2.2 R (Finset.mem_powerset.mp (Finset.mem_filter.mp hr).1) (Finset.mem_filter.mp hr).2))
  have remnant (S : Finset ℤ) (hs : S∈A) : (S\P S).card=Defect S := by
    rw [Finset.card_sdiff_of_subset (chosen S hs).1.1,card S hs]; rfl
  have len (S : Finset ℤ) (hs : S∈A) : a+1≤(P S).card := by
    rw [card S hs]
    exact large S hs
  let D := Finset.Icc 1 ((n-1)/a)
  have maps (S : Finset ℤ) (hs : S∈A) : step S∈D := by
    obtain ⟨p,ap⟩ := (chosen S hs).2
    have h := single (legal.1 S hs) (chosen S hs).1 (chosen S hs).2 (len S hs)
    have := ap.1
    exact Finset.mem_Icc.mpr ⟨by omega,(Nat.le_div_iff_mul_le pos).mpr (by omega)⟩
  have one (S) (hs : S∈A) : (S\P S).card=1 := (remnant S hs).trans (low S hs).2.1
  have grid (S) (hs : S∈A) (i) (hi : i∈S) (j) (hj : j∈S) : (step S:ℤ)∣j-i := by
    obtain ⟨x,hx⟩ := Finset.card_eq_one.mp (one S hs)
    have mark := (Finset.mem_sdiff.mp (show x∈S\P S by rw [hx];simp)).1
    obtain ⟨t,ht⟩ := isAP_nonempty (chosen S hs).1.2.1
    obtain ⟨p,ap⟩ := (chosen S hs).2
    have line (y) (hy : y∈P S) := apAt_dvd_sub ap ht hy
    have rest (y) (hy : y∈S) (diff : y≠x) : (step S:ℤ)∣y-t := by
      apply line
      by_contra miss
      exact diff (Finset.mem_singleton.mp (hx ▸ (Finset.mem_sdiff.mpr ⟨hy,miss⟩ : y∈S\P S) : y∈({x}:Finset ℤ)))
    have same : (step S:ℤ)∣x-t := by
      by_contra no
      have b := OffGridPool20258.actual_pool_bound (chosen S hs).1.1 mark line rest no
      have lt := (low S hs).2.2
      rw [←card S hs,natural] at lt
      rw [Nat.choose_two_right,Nat.mul_sub,Nat.mul_one] at b
      rw [Nat.mul_sub,Nat.mul_two] at lt
      omega
    have all (y) (hy : y∈S) : (step S:ℤ)∣y-t := by
      by_cases e : y=x
      · rwa [e]
      exact rest y hy e
    simpa using dvd_sub (all j hj) (all i hi)
  rw [budget,sum_eq]
  rw [Finset.card_eq_sum_card_fiberwise (show Set.MapsTo step (A : Set _) (D : Set _) from maps)]
  apply Finset.sum_le_sum
  intro d hd
  let B := A.filter fun S => step S=d
  have sub : B⊆A := Finset.filter_subset _ _
  have legalB : Legal (Ground n) B := ⟨fun S h => law.1 S (sub h),fun S h T g => law.2 S (sub h) T (sub g)⟩
  apply bound legalB (fun S h => (chosen S (sub h)).1) _ (fun S h => len S (sub h))
    (fun S h => one S (sub h))
  · intro S h
    rw [←(Finset.mem_filter.mp h).2]
    exact grid S (sub h)
  · intro S h
    rw [←(Finset.mem_filter.mp h).2]
    exact (chosen S (sub h)).2

#print axioms population
end JSP233.OffsetLine
