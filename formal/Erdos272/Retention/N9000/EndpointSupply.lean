module

public import Erdos272.Retention.N11000.SourceSupply

@[expose] public section
namespace JSP233.EndpointSupply
open ShortSupplyProfile20258 FringeSupplyProfile
noncomputable section
set_option autoImplicit false

private def estimate : Estimate := ⟨9000,23/2,2507/50,206/25,1,882⟩

/-- A square certificate for a quadratic with the mixed term `-k*L*b`. -/
private theorem quadratic_bound {L b k u v E : ℝ} (hD : 0 < 2*alpha-k^2)
    (hE : (u+k*v)^2+(2*alpha-k^2)*v^2 ≤ 2*(2*alpha-k^2)*E) :
    -E ≤ alpha*L^2-k*L*b+b^2/2-u*L-v*b := by
  have h : 0 ≤ 2*(2*alpha-k^2)*(alpha*L^2-k*L*b+b^2/2-u*L-v*b+E) := by
    calc
      0 ≤ ((2*alpha-k^2)*L-(u+k*v))^2 +
          (2*alpha-k^2)*(b-k*L-v)^2 +
          (2*(2*alpha-k^2)*E-((u+k*v)^2+(2*alpha-k^2)*v^2)) :=
        add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hD.le (sq_nonneg _))) (sub_nonneg.mpr hE)
      _ = _ := by ring
  have hh := nonneg_of_mul_nonneg_right h (show 0 < 2*(2*alpha-k^2) by linarith only [hD])
  linarith only [hh]

private theorem linear_bound (e : Estimate) (o : Objective) (ho : e.valid o) {N L b c : ℝ}
    (hn : e.start ≤ N) (hc : 0 ≤ c) (hcL : c ≤ L) (hp : e.value L b c ≤ e.rate*N+e.offset) :
    o.a*L+o.cWeight*c+o.bWeight*b ≤ o.target*N := by
  obtain ⟨hl,hs,h0,h1⟩ := ho
  have z := quadratic_bound (L := L) (b := b) (k := 0) (u := e.left+o.multiplier*o.a)
    (v := e.right+o.multiplier*o.bWeight) (E := e.margin o)
    (by norm_num [alpha]) (by simpa using h0)
  have endp := quadratic_bound (L := L) (b := b) (k := kappa)
    (u := e.left-e.root+o.multiplier*(o.a+o.cWeight))
    (v := e.right+o.multiplier*o.bWeight) (E := e.margin o) (by norm_num [alpha,kappa]) h1
  have lower : -(e.margin o) ≤ e.value L b c-o.multiplier*(o.a*L+o.cWeight*c+o.bWeight*b) := by
    unfold Estimate.value
    by_cases h : 0 ≤ e.root-kappa*b-o.multiplier*o.cWeight
    · nlinarith only [z,mul_nonneg hc h]
    · nlinarith only [endp,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hcL) (le_of_not_ge h)]
  apply (le_of_mul_le_mul_left _ hl)
  have ht := mul_nonneg hs (sub_nonneg.mpr hn)
  unfold Estimate.margin at lower
  nlinarith only [hp,lower,ht]

theorem of_profile {N c L b : ℕ} (lo : 9000≤N) (hc : c≤L) (left : 20*L≤3*N) (width : 4*(L+b)≤N)
    (hp : alpha*(L:ℝ)^2-kappa*c*b+(b:ℝ)^2/2 ≤ (23/2)*N+(2507/50)*L+(206/25)*b-c+882) :
    SourceSupply.Bounds N c L b := by
  have value : estimate.value L b c ≤ estimate.rate*N+estimate.offset := by
    dsimp only [estimate,Estimate.value]
    linarith only [hp]
  have ok : ∀ o∈[prefixLow,prefixMid,prefixHigh],estimate.valid o := by
    intro o h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;>
      norm_num [Estimate.valid,Estimate.margin,estimate,prefixLow,prefixMid,prefixHigh,alpha,kappa]
  have bound (o : Objective) (h : o∈[prefixLow,prefixMid,prefixHigh]) := linear_bound estimate o (ok o h)
    (by dsimp [estimate]; exact_mod_cast lo : estimate.start ≤ N) (Nat.cast_nonneg c)
    (show (c : ℝ) ≤ L by exact_mod_cast hc) value
  refine ⟨?_,?_,?_,left,width⟩
  · have h := bound prefixLow (by simp)
    dsimp only [prefixLow] at h
    exact_mod_cast (show (105 : ℝ)*(2002*L+1193*b) ≤ 19159*N+105*1810*c by linarith only [h])
  · have h := bound prefixMid (by simp)
    dsimp only [prefixMid] at h
    exact_mod_cast (show (30 : ℝ)*L+19*b ≤ 3*N+26*c by linarith only [h])
  · have h := bound prefixHigh (by simp)
    dsimp only [prefixHigh] at h
    exact_mod_cast (show (12 : ℝ)*L+4*b ≤ N+11*c by linarith only [h])

#print axioms of_profile
end
end JSP233.EndpointSupply
