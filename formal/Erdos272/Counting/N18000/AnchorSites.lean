module

public import Erdos272.Counting.TripleCodes208
public import Erdos272.Foundation.APGeometry
public import Erdos272.Counting.N84364.UniformBridge84364

@[expose] public section
namespace JSP233.AnchorWindow
open StarCompletion APGeometry TripleCodes208
open scoped Classical BigOperators
set_option autoImplicit false

/-- The missing point of a primitive three-point pattern is first, middle or last. -/
def sites (x y : ℤ) (q i : ℕ) : Finset ℤ :=
  {y-((y-x)*q)/((q:ℤ)-i), x+((y-x)*i)/q, x+((y-x)*q)/i}

def zone (x y : ℤ) (a : ℕ) : Finset ℤ :=
  {x,y} ∪ (Finset.Ico 2 a).biUnion fun q => (Indices q).biUnion (sites x y q)

def width (a : ℕ) := 2+3*∑ q∈Finset.Ico 2 a, UniformNumeric84364.phi q

theorem zone_bound (x y : ℤ) {a : ℕ} (small : a≤549) : (zone x y a).card≤width a := by
  apply (Finset.card_union_le _ _).trans
  refine Nat.add_le_add (by exact (Finset.card_insert_le _ _).trans (by simp)) ?_
  apply Finset.card_biUnion_le.trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q hq
  have h := (Finset.mem_Ico.mp hq).2.trans_le small
  rw [UniformBridge84364.phi_eq h,FastDecode208.phi_correct q (by omega),←indices_card]
  apply Finset.card_biUnion_le.trans
  have b (i : ℕ) (_ : i∈Indices q) : (sites x y q i).card≤3 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (by
      exact (Finset.card_insert_le _ _).trans (by simp)) _)
  simpa [Nat.mul_comm] using Finset.sum_le_sum b

private theorem pattern {P : Finset ℤ} {x y z : ℤ} (ap : IsAP P)
    (hx : x∈P) (hy : y∈P) (hz : z∈P) (xy : x<y) (yz : y<z) :
    ∃ q∈Finset.Ico 2 P.card, ∃ i∈Indices q, 0 < i ∧ (y-x)*q=(z-x)*i := by
  obtain ⟨d,p,h,_⟩ := (isAP_iff_exists_APAt P).mp ap
  have grid := apAt_eq_range h ⟨x,hx⟩
  have idx (w : ℤ) (hw : w∈P) :
      ∃ i∈Finset.range P.card, P.min' ⟨x,hx⟩+d*(i:ℤ)=w :=
    Finset.mem_image.mp (grid ▸ hw : w∈(Finset.range P.card).image (fun i : ℕ => P.min' ⟨x,hx⟩+d*(i:ℤ)))
  obtain ⟨u,_,xu⟩ := idx x hx
  obtain ⟨v,_,yv⟩ := idx y hy
  obtain ⟨w,hw,zw⟩ := idx z hz
  have hd := h.1
  have uv : u<v := by
    exact_mod_cast (lt_of_mul_lt_mul_left (show d*(u:ℤ)<d*(v:ℤ) by omega) hd.le)
  have vw : v<w := by
    exact_mod_cast (lt_of_mul_lt_mul_left (show d*(v:ℤ)<d*(w:ℤ) by omega) hd.le)
  obtain ⟨q,i,cop,hq,hi⟩ := Nat.exists_coprime (w-u) (v-u)
  let g := Nat.gcd (w-u) (v-u)
  have gp : 1≤g := Nat.gcd_pos_of_pos_left _ (by omega)
  have eq : w-u=g*q := by simpa only [g,Nat.mul_comm] using hq
  have ei : v-u=g*i := by simpa only [g,Nat.mul_comm] using hi
  have ip : 0 < i := Nat.pos_of_mul_pos_left (by omega : 0<g*i)
  have iq : i<q := lt_of_mul_lt_mul_left (by omega : g*i<g*q) (Nat.zero_le _)
  have size := Finset.mem_range.mp hw
  have qq := Nat.mul_le_mul_right q gp
  refine ⟨q,Finset.mem_Ico.mpr ⟨by omega,by omega⟩,i,Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr iq,cop⟩,ip,?_⟩
  have a : (v:ℤ)-u=(g:ℤ)*i := by rw [←Nat.cast_mul,←ei,Nat.cast_sub uv.le]
  have b : (w:ℤ)-u=(g:ℤ)*q := by rw [←Nat.cast_mul,←eq,Nat.cast_sub (uv.trans vw).le]
  rw [show y-x=d*((v:ℤ)-u) by linarith only [xu,yv],
      show z-x=d*((w:ℤ)-u) by linarith only [xu,zw],a,b]
  ring

theorem covered {P : Finset ℤ} {x y z : ℤ} {a : ℕ} (xy : x<y)
    (ap : IsAP P) (size : P.card≤a) (hx : x∈P) (hy : y∈P) (hz : z∈P) :
    z∈zone x y a := by
  by_cases same : z=x ∨ z=y
  · exact Finset.mem_union_left _ (by simpa using same)
  have use {q i : ℕ} (hq : q∈Finset.Ico 2 P.card) (hi : i∈Indices q)
      (inside : z∈sites x y q i) : z∈zone x y a :=
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q,Finset.mem_Ico.mpr
      ⟨(Finset.mem_Ico.mp hq).1,(Finset.mem_Ico.mp hq).2.trans_le size⟩,
      Finset.mem_biUnion.mpr ⟨i,hi,inside⟩⟩)
  rcases lt_or_ge z x with h|h
  · obtain ⟨q,hq,i,hi,_,eq⟩ := pattern ap hz hx hy h xy
    have lt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    apply use hq hi
    have e : (y-x)*q=(y-z)*((q:ℤ)-i) := by linarith only [eq]
    simp only [sites,Finset.mem_insert,Finset.mem_singleton,e,Int.mul_ediv_cancel _ (by omega : (q:ℤ)-i≠0)]
    exact Or.inl (by omega)
  rcases lt_or_ge z y with t|t
  · obtain ⟨q,hq,i,hi,_,eq⟩ := pattern ap hx hz hy (by omega) t
    have := (Finset.mem_Ico.mp hq).1
    apply use hq hi
    simp only [sites,Finset.mem_insert,Finset.mem_singleton,←eq,Int.mul_ediv_cancel _ (by omega : (q:ℤ)≠0)]
    exact Or.inr (Or.inl (by omega))
  · obtain ⟨q,hq,i,hi,ip,eq⟩ := pattern ap hx hy hz xy (by omega)
    apply use hq hi
    simp only [sites,Finset.mem_insert,Finset.mem_singleton,eq,Int.mul_ediv_cancel _ (by omega : (i:ℤ)≠0)]
    exact Or.inr (Or.inr (by omega))

end JSP233.AnchorWindow
