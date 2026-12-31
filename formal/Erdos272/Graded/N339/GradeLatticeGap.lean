module

public import Erdos272.Graded.N339.GradeCentralHoles

@[expose] public section
namespace JSP233.GradeCorner
open StarCompletion APGeometry APCount41 APClasses88404 GradeMass GradeBlank
open CosetWindow (line line_card)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {n d r : ℕ} {F A : Finset (Finset ℤ)}

variable {p : ℤ × ℤ} {c : ℤ} {S I : Finset ℤ}

def indices (d : ℕ) (c : ℤ) (p : ℤ × ℤ) :=
  ((c-p.1).toNat/d,(p.2-c).toNat/d)

theorem locate (_pos : 0<d) (b : Inside n r d c p) :
    let a := indices d c p
    0<a.1 ∧ 0<a.2 ∧ c-p.1=(d:ℤ)*a.1 ∧ p.2-c=(d:ℤ)*a.2 := by
  obtain ⟨_,_,left,right,div,dvd⟩ := b
  have aux (z : ℤ) (l : 0<z) (h : (d:ℤ)∣z) : 0<z.toNat/d ∧ z=(d:ℤ)*(z.toNat/d:ℕ) := by
    have dd : d∣z.toNat := by
      exact_mod_cast (show (d:ℤ)∣(z.toNat:ℤ) by rw [Int.toNat_of_nonneg l.le]; exact h)
    have e := Nat.mul_div_cancel' dd
    have pos : 0<z.toNat/d := by
      by_contra! a
      rw [Nat.eq_zero_of_le_zero a,Nat.mul_zero] at e
      omega
    refine ⟨pos,?_⟩
    rw [←Nat.cast_mul,e,Int.toNat_of_nonneg l.le]
  obtain ⟨u,e⟩ := aux _ (sub_pos.mpr left) div
  obtain ⟨v,f⟩ := aux _ (sub_pos.mpr right) dvd
  exact ⟨u,v,e,f⟩

def gap (d : ℕ) (c : ℤ) (p : ℤ × ℤ) :=
  (indices d c p).1+(indices d c p).2

/-- If y-x=d*g and the two hits are consecutive on the line
of step d, every AP through them in S has step divisible by g. -/
private theorem multiple {x y e : ℤ} {g : ℕ} (pos : 0<d)
    (order : x<y) (eq : y-x=(d:ℤ)*g)
    (inside : I⊆S) (h : APAt e x I) (hx : x∈I) (hy : y∈I)
    (adj : ∀ z∈S,x<z → z<y → ¬(d:ℤ)∣z-x) : (g:ℤ)∣e := by
  have div := apAt_dvd_sub h hx hy
  let m := ((d:ℤ)*e)%(y-x)
  have small : m<y-x := Int.emod_lt_of_pos _ (by omega)
  have a : (d:ℤ)∣m := by
    unfold m
    rw [Int.emod_def]
    exact dvd_sub (dvd_mul_right ..) (dvd_mul_of_dvd_left (show (d:ℤ)∣y-x from ⟨_,eq⟩) _)
  have b : e∣m := by
    unfold m
    rw [Int.emod_def]
    exact dvd_sub (dvd_mul_left ..) (dvd_mul_of_dvd_left div _)
  have zero : m=0 := by
    have : 0≤m := Int.emod_nonneg _ (by omega)
    by_contra nz
    have inI := apAt_fill h hx hy (show x≤x+m by omega) (by omega) (by simpa using b)
    apply adj (x+m) (inside inI) (by omega) (by omega)
    simpa using a
  have both : y-x∣(d:ℤ)*e := Int.dvd_of_emod_eq_zero zero
  rw [eq] at both
  exact (mul_dvd_mul_iff_left (by omega : (d:ℤ)≠0)).mp both

theorem grid (law : Legal (Ground n) F) (cov : Covered n r F)
    (pos : 0<d) (b : Inside n r d c p) (hs : S∈F) (cl : Clamped d p S) :
    ∀ z∈S,z∈middle n r → (gap d c p:ℤ)∣z-p.1 := by
  obtain ⟨J,hJ,wide⟩ := cov
  have ap : IsAP (S∩J) := by
    by_cases same : S=J
    · rw [same,Finset.inter_self]
      exact is_ap hJ
    exact law.2 S hs J (subset F 1 hJ) same
  have x := Finset.mem_inter.mpr ⟨cl.1,wide b.1⟩
  have y := Finset.mem_inter.mpr ⟨cl.2.1,wide b.2.1⟩
  obtain ⟨_,_,rep⟩ := actual_step ap
  have eq : p.2-p.1=(d:ℤ)*gap d c p := by
    obtain ⟨_,_,u,v⟩ := locate pos b
    rw [gap,Nat.cast_add,mul_add,←u,←v]
    omega
  have h := multiple pos (b.2.2.1.trans b.2.2.2.1) eq Finset.inter_subset_left
    (apAt_rebase rep x) x y cl.2.2
  intro z hz hm
  exact h.trans (apAt_dvd_sub rep x (Finset.mem_inter.mpr ⟨hz,wide hm⟩))

def cell (n r g : ℕ) := 2*r+45+((n-2*r-1)/g+1)

/-- Delete the inaccessible part of the central interval before
charging a fixed pair. -/
theorem pair (hi : n≤399) (size : 2*r<n)
    (law : Legal (Ground n) F) (cov : Covered n r F)
    (pos : 0<d) (b : Inside n r d c p)
    (sub : A⊆F) (cl : ∀ S∈A,Clamped d p S) :
    mass A≤cell n r (gap d c p) := by
  let W := middle n r
  let D := W.filter fun z => (gap d c p:ℤ)∣z-p.1
  have order := b.2.2.1.trans b.2.2.2.1
  have small : W⊆Ground n := by
    intro z hz
    have := Finset.mem_Icc.mp hz
    exact (mem_ground n z).mpr (by omega)
  have lim : D.card≤(n-2*r-1)/gap d c p+1 := by
    have y := between (a:=r+1) (b:=n-r) (d:=gap d c p) (T:=D)
      (t:=p.1) (by have := (mem_ground n _).mp (small b.1);omega) (by
        intro z hz
        have := Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1
        omega) (fun z hz => (Finset.mem_filter.mp hz).2)
    rwa [show n-r-(r+1)=n-2*r-1 by omega] at y
  have bad (S) (hs : S∈A) : Disjoint S (W\D) := by
    apply Finset.disjoint_left.mpr
    intro z hz h
    obtain ⟨i,j⟩ := Finset.mem_sdiff.mp h
    exact j (Finset.mem_filter.mpr ⟨i,grid law cov pos b (sub hs) (cl S hs) z hz i⟩)
  have legal : Legal (Ground n) A := ⟨fun S h => law.1 S (sub h),
    fun S h T g => law.2 S (sub h) T (sub g)⟩
  have h := GradeFlow.pair_mass legal order (fun S hs => (cl S hs).1)
    (fun S hs => (cl S hs).2.1) (by omega) (Finset.sdiff_subset.trans small) bad
  have fee : SpikeWeight.extra (p.2-p.1).toNat GradeFlow.spikes≤12 := by
    simp only [SpikeWeight.extra,GradeFlow.spikes,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    split_ifs <;> omega
  have whole : W.card=n-2*r := by unfold W middle;rw [Int.card_Icc];omega
  have eq := Finset.card_sdiff_add_card_eq_card (show D⊆W from Finset.filter_subset ..)
  unfold cell mass
  omega

end JSP233.GradeCorner
