module

public import Erdos272.Arithmetic.Bonferroni132
public import Erdos272.Resources.ResourceSymmetry56

@[expose] public section
namespace JSP233.SymmetricSieve
open Bonferroni132 ResourceSymmetry56 CoprimeDensity52 MiddleJoint51
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

def twice (n : ℕ) := n*n-n

def singles (s : ℕ) (ps : List ℕ) := (ps.map (fun p => twice (s/p))).sum

def couples (s p : ℕ) (ps : List ℕ) :=
  (ps.map (fun q => twice ((s+p*q-1)/(p*q)))).sum

def doubles (s : ℕ) : List ℕ → ℕ
  | [] => 0
  | p::ps => couples s p ps+doubles s ps

private def bad (a b d : ℕ) := ((Finset.Ioc a b).filter fun t => d∣t).offDiag

private theorem mono {u v : ℕ} (le : u≤v) : twice u≤twice v := by
  have := Nat.mul_le_mul le (Nat.sub_le_sub_right le 1)
  simpa only [twice,Nat.mul_sub,Nat.mul_one] using this

private theorem multiple {a b d : ℕ} (ab : a≤b) (dp : 0<d) :
    twice ((b-a)/d)≤(bad a b d).card ∧ (bad a b d).card≤twice ((b-a+d-1)/d) := by
  let X := (Finset.Ioc a b).filter (fun t => d∣t)
  let M := fun n => (Finset.Icc 1 n).filter (fun t => d∣t)
  have split : M b = M a ∪ X := by
    ext t
    simp only [M,X,Finset.mem_union,Finset.mem_filter,Finset.mem_Icc,Finset.mem_Ioc]
    grind
  have dis : Disjoint (M a) X := by
    apply Finset.disjoint_left.mpr
    intro t ht hx
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).2
    have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hx).1).1
    omega
  have eq := congrArg Finset.card split
  rw [Finset.card_union_of_disjoint dis] at eq
  dsimp only [M] at eq
  rw [card_multiples_Icc,card_multiples_Icc] at eq
  have l := Nat.div_add_mod a d
  have h := Nat.div_add_mod b d
  have r := Nat.mod_lt a dp
  have t := Nat.mod_lt b dp
  rw [eq,Nat.mul_add] at h
  have low : (b-a)/d≤X.card := by
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul dp,Nat.succ_mul,Nat.mul_comm X.card]
    omega
  have high : X.card≤(b-a+d-1)/d := by
    rw [Nat.le_div_iff_mul_le dp,Nat.mul_comm]
    omega
  change _≤X.offDiag.card ∧ X.offDiag.card≤_
  rw [Finset.offDiag_card]
  exact ⟨mono low,mono high⟩

private theorem first {a b : ℕ} (ab : a≤b) {ps : List ℕ}
    (ok : ∀ p∈ps, 1<p) : singles (b-a) ps ≤ cardSum (bad a b) ps := by
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih =>
    simp only [singles,cardSum,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (multiple ab (Nat.zero_lt_of_lt (ok p (by simp)))).1
      (ih fun q hq => ok q (by simp [hq]))

private theorem next {a b p : ℕ} (ab : a≤b) (hp : 1<p) {ps : List ℕ}
    (ok : ∀ q∈ps, 1<q) (cop : ∀ q∈ps, p.Coprime q) :
    baseCost (bad a b) (bad a b p) ps ≤ couples (b-a) p ps := by
  induction ps with
  | nil => exact le_rfl
  | cons q ps ih =>
    have both := cop q (by simp)
    have sub : bad a b q ∩ bad a b p ⊆ bad a b (p*q) := by
      intro z hz
      simp only [bad,Finset.mem_inter,Finset.mem_offDiag,Finset.mem_filter] at hz ⊢
      exact ⟨⟨hz.1.1.1,both.mul_dvd_of_dvd_of_dvd hz.2.1.2 hz.1.1.2⟩,
        ⟨hz.1.2.1.1,both.mul_dvd_of_dvd_of_dvd hz.2.2.1.2 hz.1.2.1.2⟩,hz.1.2.2⟩
    have qp := ok q (by simp)
    simp only [baseCost,couples,List.map_cons,List.sum_cons]
    exact Nat.add_le_add ((Finset.card_le_card sub).trans
      (multiple ab (show 0<p*q by exact Nat.mul_pos (by omega) (by omega))).2)
      (ih (fun i hi => ok i (by simp [hi])) fun i hi => cop i (by simp [hi]))

private theorem second {a b : ℕ} (ab : a≤b) {ps : List ℕ}
    (ok : ∀ p∈ps, 1<p) (cop : ps.Pairwise Nat.Coprime) :
    pairCost (bad a b) ps ≤ doubles (b-a) ps := by
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih =>
    have good : ∀ q∈ps,1<q := fun q hq => ok q (by simp [hq])
    obtain ⟨h,r⟩ := List.pairwise_cons.mp cop
    exact Nat.add_le_add (next ab (ok p (by simp)) good h) (ih good r)

/-- Count both orientations. A coprime pair cannot have two coordinates
divisible by one of the chosen integers. Only double overlaps are needed. -/
theorem bound {a b : ℕ} (ab : a≤b) {ps : List ℕ}
    (ok : ∀ p∈ps, 1<p) (cop : ps.Pairwise Nat.Coprime) :
    2*(UpperTriangle a b).card + singles (b-a) ps ≤ twice (b-a) + doubles (b-a) ps := by
  let D := poolUnion (bad a b) ps
  let T := UpperTriangle a b
  let V := T.image Prod.swap
  have dis : Disjoint T V := by
    apply Finset.disjoint_left.mpr
    intro p hp hv
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hv
    have h := (mem_triangle.mp hp).2.2.2.2.2
    have := (mem_triangle.mp hq).2.2.2.2.2
    exact (not_lt_of_ge this.le) h
  have good {z} (hz : z∈T∪V) : z∈(Finset.Ioc a b).offDiag ∧ z.1.Coprime z.2 := by
    simp only [Finset.mem_offDiag,Finset.mem_Ioc]
    rcases Finset.mem_union.mp hz with h|h
    · obtain ⟨l,r,u,v,c,t⟩ := mem_triangle.mp h
      exact ⟨⟨⟨l,r⟩,⟨u,v⟩,t.ne⟩,c⟩
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨l,r,u,v,c,t⟩ := mem_triangle.mp hq
    exact ⟨⟨⟨u,v⟩,⟨l,r⟩,t.ne'⟩,c.symm⟩
  have sep : Disjoint (T∪V) D := by
    apply Finset.disjoint_left.mpr
    intro z hz hd
    obtain ⟨d,hd,hit⟩ := (mem_pool_union (bad a b) ps z).mp hd
    obtain ⟨x,y,_⟩ := Finset.mem_offDiag.mp hit
    have div := Nat.dvd_gcd (Finset.mem_filter.mp x).2 (Finset.mem_filter.mp y).2
    have eq := Nat.eq_one_of_dvd_one (show d∣1 by rwa [←(good hz).2.gcd_eq_one])
    exact (ok d hd).ne' eq
  have sub : (T∪V)∪D ⊆ (Finset.Ioc a b).offDiag := by
    intro z hz
    rcases Finset.mem_union.mp hz with h|h
    · exact (good h).1
    obtain ⟨d,_,hit⟩ := (mem_pool_union (bad a b) ps z).mp h
    obtain ⟨x,y,ne⟩ := Finset.mem_offDiag.mp hit
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp x).1,(Finset.mem_filter.mp y).1,ne⟩
  have count := Finset.card_le_card sub
  have eq : V.card=T.card := Finset.card_image_of_injective _ Prod.swap_injective
  rw [Finset.card_union_of_disjoint sep,Finset.card_union_of_disjoint dis,eq,
    Finset.offDiag_card,Nat.card_Ioc] at count
  have fee := card_union_bonferroni (bad a b) ∅ ps
  have zero : baseCost (bad a b) ∅ ps=0 := by simp [baseCost]
  rw [zero,Finset.card_empty,Finset.empty_union] at fee
  have := first ab ok
  have := second ab ok cop
  change 2*T.card+_≤_
  unfold twice
  dsimp only [D] at count
  omega

#print axioms bound
end
end JSP233.SymmetricSieve
