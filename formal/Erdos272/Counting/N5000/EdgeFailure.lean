module

public import Erdos272.Counting.N5000.EdgeGeometry
public import Mathlib.Data.Nat.PrimeFin

@[expose] public section
namespace JSP233.EdgeWindow
open StarCompletion APGeometry APCount41
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

private theorem some_break {x y z : ℤ} {b d g : ℕ} {S : Finset ℤ} (gp : 0<g)
    (mid : Reach x y b S) (bd : b∣d) (dg : d∣g)
    (div : (d:ℤ)∣z-x) (good : Reach x z d S) (bad : ¬Reach x z b S) :
    ∃ t∈g.divisors, ∃ p∈t.primeFactors, Break x y S t p (decide (x≤z)) := by
  let A := g.divisors.filter fun t => b∣t ∧ t∣d ∧ Reach x z t S
  have mem : d∈A := Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dg,gp.ne'⟩,bd,dvd_refl _,good⟩
  obtain ⟨t,ht,minimal⟩ := Finset.exists_min_image A id ⟨d,mem⟩
  obtain ⟨tg,bt,td,ok⟩ := Finset.mem_filter.mp ht
  have tp := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors tg) gp
  have bp := Nat.pos_of_dvd_of_pos bt tp
  have ne : t≠b := by rintro rfl; exact bad ok
  obtain ⟨k,eq⟩ := bt
  have kl : k≠1 := by rintro rfl; simp at eq; exact ne eq
  obtain ⟨p,pr,pk⟩ := Nat.exists_prime_and_dvd kl
  have pt : p∣t := eq ▸ dvd_mul_of_dvd_right pk b
  have sm : t/p<t := Nat.div_lt_self tp pr.one_lt
  have sub : b∣t/p := by rw [eq,Nat.mul_div_assoc _ pk]; exact dvd_mul_right _ _
  have small : t/p∣t := Nat.div_dvd_of_dvd pt
  refine ⟨t,tg,p,Nat.mem_primeFactors.mpr ⟨pr,pt,tp.ne'⟩,mid.mono sub,z,rfl,?_,ok,?_⟩
  · exact dvd_trans (by exact_mod_cast td : (t:ℤ)∣d) div
  · intro h
    exact sm.not_ge (minimal _ (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨dvd_trans small (Nat.dvd_of_mem_divisors tg),gp.ne'⟩,sub,dvd_trans small td,h⟩))

private theorem complete {x : ℤ} {b : ℕ} {S : Finset ℤ} (hx : x∈S) (bp : 0<b)
    (grid : ∀ z∈S,(b:ℤ)∣z-x) (full : ∀ z∈S,Reach x z b S) : IsAP S := by
  have ne : S.Nonempty := ⟨x,hx⟩
  obtain ⟨lo,low⟩ := low_spec ne
  obtain ⟨hi,high⟩ := high_spec ne
  refine (isAP_iff_exists_APAt _).mpr ⟨b,x,⟨by exact_mod_cast bp,Low S,High S,?_⟩,hx⟩
  intro z
  refine ⟨fun h => ⟨low z h,high z h,grid z h⟩,?_⟩
  rintro ⟨l,u,m⟩
  rcases le_total z x with h|h
  · exact full _ lo z (by omega) (by omega) m
  · exact full _ hi z (by omega) (by omega) m

/-- Every shared site comes with a full grid up to that site. If the
available middle steps are gcd closed, their least element divides every
step. An incomplete trace must then break along an edge of the divisor lattice. -/
theorem obstruction {x y : ℤ} {g : ℕ} {S : Finset ℤ} (gp : 0<g)
    (hx : x∈S) (bad : ¬IsAP S)
    (seen : ∀ z∈S,∃ d, Contains x y g S d ∧ (d:ℤ)∣z-x ∧ Reach x z d S) :
    ∃ t∈g.divisors, Missing x y g S t ∨ ∃ p∈t.primeFactors, ∃ side, Break x y S t p side := by
  obtain ⟨i,hi,_⟩ := seen x hx
  let A := g.divisors.filter fun d => Reach x y d S
  have mem : i∈A := Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hi.1,gp.ne'⟩,hi.2⟩
  obtain ⟨b,hb,least⟩ := Finset.exists_min_image A id ⟨i,mem⟩
  obtain ⟨bg,mid⟩ := Finset.mem_filter.mp hb
  have bd := Nat.dvd_of_mem_divisors bg
  have bp := Nat.pos_of_dvd_of_pos bd gp
  by_cases impure : ∃ t∈g.divisors, Missing x y g S t
  · obtain ⟨t,ht,w⟩ := impure
    exact ⟨t,ht,.inl w⟩
  have divides (d) (h : Contains x y g S d) : b∣d := by
    have gd := Nat.gcd_dvd_left b d
    have mem := Nat.mem_divisors.mpr ⟨dvd_trans gd bd,gp.ne'⟩
    have good : Reach x y (Nat.gcd b d) S := by
      by_contra no
      exact impure ⟨_,mem,no,b,d,⟨bd,mid⟩,h,rfl⟩
    have small : b≤Nat.gcd b d := least _ (Finset.mem_filter.mpr ⟨mem,good⟩)
    exact dvd_trans (dvd_of_eq (le_antisymm small (Nat.le_of_dvd bp gd))) (Nat.gcd_dvd_right b d)
  have grid (z) (hz : z∈S) : (b:ℤ)∣z-x := by
    obtain ⟨d,h,div,_⟩ := seen z hz
    exact dvd_trans (by exact_mod_cast divides d h : (b:ℤ)∣d) div
  have fail : ¬∀ z∈S,Reach x z b S := fun all => bad (complete hx bp grid all)
  push Not at fail
  obtain ⟨z,hz,no⟩ := fail
  obtain ⟨d,h,div,good⟩ := seen z hz
  obtain ⟨t,tg,p,pt,br⟩ := some_break gp mid (divides d h) h.1 div good no
  exact ⟨t,tg,.inr ⟨p,pt,_,br⟩⟩

#print axioms obstruction
end
end JSP233.EdgeWindow
