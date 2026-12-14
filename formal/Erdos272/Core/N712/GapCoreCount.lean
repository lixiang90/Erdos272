module

public import Erdos272.Core.N712.GapCoreNear

@[expose] public section
namespace JSP233.GapCore
open StarCompletion APGeometry SourceBridge208 NearAP36 IntrinsicTriples208
open CoreNormal200000 PairPool200000
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
variable {S P : Finset ℤ} {x v : ℤ} {u : ℕ}

def site (x v : ℤ) (u i : ℕ) := x+v*(2*(u:ℤ)+i)
def row (u j : ℕ) := (Finset.range j).filter fun i : ℕ =>
  (Int.gcd (2*(u:ℤ)+i) (2*(u:ℤ)+j) : ℤ) ∣ 2*(u:ℤ)-1
def near (a u : ℕ) := ∑ j∈Finset.range a,(row u j).card

/-- A progression containing the outside point and the two specified
sites would have to fill the gap adjacent to the core. -/
private theorem no_cover (hx : x∈S) (nv : v≠0) (pu : 0<u)
    (hole : x+v*(2*(u:ℤ)-1)∉S)
    {i j : ℕ} (hi : site x v u i∈S) (hj : site x v u j∈S)
    (hit : i∈row u j) : ({x,site x v u i,site x v u j} : Finset ℤ)∈Pool S := by
  obtain ⟨lt,div⟩ := Finset.mem_filter.mp hit
  have ij := Finset.mem_range.mp lt
  have distinct : site x v u i ≠ site x v u j := by
    intro e
    have := mul_left_cancel₀ nv (add_left_cancel e)
    omega
  have outside (k : ℕ) : x≠site x v u k := by
    intro e
    unfold site at e
    have := mul_eq_zero.mp (show v*(2*(u:ℤ)+k)=0 by omega)
    omega
  apply mem_pool.mpr
  refine ⟨Finset.insert_subset_iff.mpr ⟨hx,Finset.insert_subset_iff.mpr
    ⟨hi,Finset.singleton_subset_iff.mpr hj⟩⟩,by simp [outside,distinct],?_⟩
  rintro ⟨R,ap,pts,sub⟩
  obtain ⟨d,p,atR,_⟩ := (isAP_iff_exists_APAt R).mp ap
  obtain ⟨xr,tail⟩ := Finset.insert_subset_iff.mp pts
  obtain ⟨ir,rest⟩ := Finset.insert_subset_iff.mp tail
  have first : d∣v*(2*(u:ℤ)+i) := by simpa only [site,add_sub_cancel_left] using apAt_dvd_sub atR xr ir
  have second : d∣v*(2*(u:ℤ)+j) := by
    simpa only [site,add_sub_cancel_left] using apAt_dvd_sub atR xr (Finset.singleton_subset_iff.mp rest)
  have joined : d ∣ v*(Int.gcd (2*(u:ℤ)+i) (2*(u:ℤ)+j):ℤ) := by
    rw [Int.gcd_eq_gcd_ab,mul_add]
    apply dvd_add
    · convert dvd_mul_of_dvd_left first (Int.gcdA (2*(u:ℤ)+i) (2*(u:ℤ)+j)) using 1
      ring
    · convert dvd_mul_of_dvd_left second (Int.gcdB (2*(u:ℤ)+i) (2*(u:ℤ)+j)) using 1
      ring
  have dv := dvd_trans joined (mul_dvd_mul_left v div)
  apply hole
  apply sub
  have pos : 0≤2*(u:ℤ)-1 := by omega
  have le : 2*(u:ℤ)-1≤2*(u:ℤ)+i := by omega
  rcases lt_or_gt_of_ne nv with neg|posv
  · apply apAt_fill atR ir xr
    · unfold site;linarith only [mul_le_mul_of_nonpos_left le neg.le]
    · linarith only [mul_nonpos_of_nonpos_of_nonneg neg.le pos]
    simpa only [site,add_sub_add_left_eq_sub] using dvd_sub dv first
  · apply apAt_fill atR xr ir
    · linarith only [mul_nonneg posv.le pos]
    · unfold site;linarith only [mul_le_mul_of_nonneg_left le posv.le]
    simpa only [add_sub_cancel_left] using dv

theorem near_bound (sub : P⊆S) (hx : x∈S) (nv : v≠0) (pu : 0<u)
    (hole : x+v*(2*(u:ℤ)-1)∉S)
    (core : ∀ i : ℕ, i<P.card → x+v*(2*(u:ℤ)+i)∈P) :
    near P.card u≤(GoodPairs S P x).card := by
  classical
  let f := site x v u
  have inj : Function.Injective f := by
    intro i j e
    have := mul_left_cancel₀ nv (add_left_cancel e)
    omega
  let A := fun j => (row u j).image (fun i => ({f i,f j} : Finset ℤ))
  have inside : (Finset.range P.card).biUnion A⊆GoodPairs S P x := by
    intro Q hQ
    obtain ⟨j,le,h⟩ := Finset.mem_biUnion.mp hQ
    obtain ⟨i,mem,rfl⟩ := Finset.mem_image.mp h
    have ij := Finset.mem_range.mp (Finset.mem_filter.mp mem).1
    have jj := Finset.mem_range.mp le
    have pi : f i∈P := core i (lt_trans ij jj)
    have pj : f j∈P := core j jj
    have diff := inj.ne ij.ne
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset_iff.mpr ⟨pi,Finset.singleton_subset_iff.mpr pj⟩,
        by simp [diff]⟩,no_cover hx nv pu hole (sub pi) (sub pj) mem⟩
  have mem {j z} (h : z∈A j) : f j∈z ∧ ∀ k, f k∈z → k≤j := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    have ij := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    refine ⟨by simp,?_⟩
    intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton,inj.eq_iff] at hk
    omega
  have sep : Set.PairwiseDisjoint (↑(Finset.range P.card)) A := by
    intro j _ k _ ne
    exact Finset.disjoint_left.mpr fun z a b =>
      ne (le_antisymm ((mem b).2 j (mem a).1) ((mem a).2 k (mem b).1))
  have cap := Finset.card_le_card inside
  rw [Finset.card_biUnion sep] at cap
  apply le_trans _ cap
  refine Finset.sum_le_sum fun j _ => le_of_eq (Finset.card_image_of_injOn ?_).symm
  intro i hi k _ eq
  have ij := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have b : f i∈({f k,f j} : Finset ℤ) := by
    change ({f i,f j} : Finset ℤ) = {f k,f j} at eq
    rw [←eq]
    exact Finset.mem_insert_self _ _
  simp only [Finset.mem_insert,Finset.mem_singleton,inj.eq_iff] at b
  omega

#print axioms near_bound
end
end JSP233.GapCore
