module

public import Erdos272.Graded.N339.GradeMidpoint
import all Erdos272.Graded.N365.GradeSide

@[expose] public section
namespace JSP233.GradeMidpoint
open StarCompletion APGeometry APCount41 SourceBridge208 IntrinsicTriples208 GradeOrbit
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {d p x y t r : ℤ} {E : ℕ} {P S Q : Finset ℤ}

theorem twice (mem : Q∈bucket S d p {x}) : d∣2*(x-p) := by
  obtain ⟨_,A,sites⟩ := Finset.mem_filter.mp mem
  obtain ⟨a,ha,b,hb,_,_,eq,_⟩ := GradeOrbit.midpoint sites
  rw [show 2*(x-p)=a-p+(b-p) by omega]
  exact dvd_add (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2

private theorem divide (pos : 0<d) (yes : d∣2*(x-p)) (no : ¬d∣x-p) :
    ∃ t : ℤ,0<t ∧ d=2*t ∧ d∣x-p-t := by
  obtain ⟨k,eq⟩ := yes
  have odd : ¬2∣k := by
    rintro ⟨v,h⟩
    rw [h,←mul_assoc,mul_comm d 2,mul_assoc] at eq
    exact no ⟨v,by omega⟩
  let i := k/2
  have form : k=2*i+1 := by unfold i;omega
  have de : d=2*(x-p-d*i) := by
    rw [form] at eq
    linarith only [eq]
  exact ⟨x-p-d*i,by omega,de,i,by omega⟩

private theorem lattice (_pos : 0<t) (inc : P⊆line S (2*t) p)
    (align : 2*t∣x-p-t) (a : y∈P) :
    ∃ i : ℤ,¬2∣i ∧ y=x+i*t := by
  have u := dvd_sub (Finset.mem_filter.mp (inc a)).2 align
  obtain ⟨i,eq⟩ := u
  exact ⟨2*i-1,by omega,by linarith only [eq]⟩

private theorem flanks (pos : 0<t) (ap : APAt (2*t) p P)
    (inc : P⊆line S (2*t) p) (align : 2*t∣x-p-t)
    (a b : ℤ) (ha : a∈P) (hb : b∈P) (_ax : a<x) (eq : b=2*x-a)
    (far : a≤x+(-r)*t) :
    ∀ i : ℤ, (-r) ≤ i → i ≤ r → ¬2∣i → x+i*t∈S := by
  intro i l u odd
  have lb := mul_le_mul_of_nonneg_right l pos.le
  have ub := mul_le_mul_of_nonneg_right u pos.le
  rw [neg_mul] at far lb
  have div : 2*t ∣ x+i*t-a := by
    obtain ⟨k,o,g⟩ := lattice pos inc align ha
    obtain ⟨z,hz⟩ := (by omega : 2∣i-k)
    exact ⟨z,by rw [g];linarith only [congrArg (· * t) hz]⟩
  exact (Finset.mem_filter.mp (inc (apAt_fill ap ha hb (by omega) (by omega) div))).1

private theorem missing (pos : 0<t) (_range : r=3 ∨ r=5)
    (out : x∈others S (2*t) p) (_few : (others S (2*t) p).card≤3)
    (small : (others S (2*t) p).card≤r-1) :
    ∃ i : ℤ, (-r) ≤ i ∧ i ≤ r ∧ x+i*t∉S := by
  by_contra! full
  have use (i : ℤ) (l : -r≤2*i) (u : 2*i≤r) : x+2*i*t∈others S (2*t) p := by
    apply Finset.mem_sdiff.mpr
    refine ⟨full _ l u,fun h => ?_⟩
    have b := dvd_sub (Finset.mem_filter.mp h).2 (dvd_mul_right (2*t) i)
    rw [show x+2*i*t-p-2*t*i=x-p by ring] at b
    exact (Finset.mem_sdiff.mp out).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp out).1,b⟩)
  let V := Finset.Icc (-(r/2)) (r/2)
  let f (i : ℤ) := x+2*i*t
  have sub : V.image f⊆others S (2*t) p := by
    apply Finset.image_subset_iff.mpr
    intro i hi
    obtain ⟨l,h⟩ := Finset.mem_Icc.mp hi
    exact use i (by omega) (by omega)
  have b := Finset.card_le_card sub
  have inj : Function.Injective f := by
    intro i j eq
    have h : 2*i*t=2*j*t := add_left_cancel eq
    have := mul_right_cancel₀ pos.ne' h
    omega
  rw [Finset.card_image_of_injective _ inj] at b
  unfold V at b
  rw [Int.card_Icc] at b
  omega

/-- If two or three different core pairs have midpoint x, they
force an alternating run around x. -/
theorem short (ap : APAt d p P) (inc : P⊆line S d p) (big : E≤P.card)
    (out : x∈others S d p) (few : (others S d p).card≤3)
    (all : ∀ y∈S,d∣2*(y-p)) (no : ¬rare E S) :
    (bucket S d p {x}).card ≤ (line S d p).card-P.card+
      (if (others S d p).card≤2 then 1 else 2) := by
  have inS := (Finset.mem_sdiff.mp out).1
  have off : ¬d∣x-p := fun h => (Finset.mem_sdiff.mp out).2
    (Finset.mem_filter.mpr ⟨inS,h⟩)
  obtain ⟨t,pos,rfl,align⟩ := divide ap.1 (all x inS) off
  have same (y) (hy : y∈S) : t∣y-x := by
    have g := dvd_sub (all y hy) (all x inS)
    rw [←mul_sub,show y-p-(x-p)=y-x by omega] at g
    exact (mul_dvd_mul_iff_left (by decide : (2:ℤ)≠0)).mp g
  let r : ℤ := if (others S (2*t) p).card≤2 then 3 else 5
  have ends : r=3 ∨ r=5 := by unfold r;split <;> omega
  let G (z : ℤ) := ({z,x,2*x-z} : Finset ℤ)
  let L := if (others S (2*t) p).card≤2 then ({x-t} : Finset ℤ) else {x-t,x-3*t}
  have room : L.card≤(if (others S (2*t) p).card≤2 then 1 else 2) := by
    unfold L
    split
    · simp
    exact (Finset.card_insert_le ..).trans (by simp)
  have sub : bucket S (2*t) p {x}⊆((line S (2*t) p\P)∪L).image G := by
    intro Q hQ
    obtain ⟨_,A,sites⟩ := Finset.mem_filter.mp hQ
    obtain ⟨a,ha,b,hb,ax,_,eq,g⟩ := GradeOrbit.midpoint sites
    by_cases pa : a∈P
    swap
    · exact Finset.mem_image.mpr ⟨a,Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha,pa⟩),
        by unfold G;rw [g,eq]⟩
    by_cases pb : b∈P
    swap
    · refine Finset.mem_image.mpr ⟨b,Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hb,pb⟩),?_⟩
      unfold G
      rw [show 2*x-b=a by omega,g]
      ext z; simp only [Finset.mem_insert,Finset.mem_singleton];tauto
    have close : x+(-r)*t<a := by
      by_contra! far
      apply no
      refine ⟨t.toNat,by omega,?_,?_⟩
      · rw [Int.toNat_of_nonneg pos.le]
        refine ⟨x,inS,same,r,by omega,by omega,flanks pos ap inc align a b pa pb ax eq far,
          missing pos ends out few ?_⟩
        unfold r;split <;> omega
      · rw [Int.toNat_of_nonneg pos.le]
        exact ⟨P,p,inc.trans (Finset.filter_subset ..),big,ap⟩
    obtain ⟨i,odd,f⟩ := lattice pos inc align pa
    have lt : i<0 := lt_of_mul_lt_mul_right
      (by rw [zero_mul];omega : i*t<0*t) pos.le
    have gt : -r < i := lt_of_mul_lt_mul_right (by omega : -r*t < i*t) pos.le
    have mem : a∈L := by
      unfold L
      unfold r at gt
      split_ifs at gt ⊢
      · rw [Finset.mem_singleton,f,show i= -1 by omega];ring
      rw [Finset.mem_insert,Finset.mem_singleton,f]
      rcases (show i= -1 ∨ i= -3 by omega) with rfl|rfl
      · left;ring
      right;ring
    exact Finset.mem_image.mpr ⟨a,Finset.mem_union_right _ mem,by unfold G;rw [g,eq]⟩
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans
    ((Finset.card_union_le ..).trans (Nat.add_le_add (Finset.card_sdiff_of_subset inc).le room)))

end
end JSP233.GradeMidpoint
