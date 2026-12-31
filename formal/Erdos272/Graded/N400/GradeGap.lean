module

public import Erdos272.Resources.ExteriorWitness36

@[expose] public section
namespace JSP233.GradeGap
open StarCompletion PrivatePairExistence StepHall33 LongTerminal35 ExteriorWitness36
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2100000

def exceptions : Finset (ℕ×ℕ) := {(4,1),(6,1),(8,3),(10,3),(12,5),(14,5),(16,7),(18,7),(22,9),(26,11),(30,13)}

/-- The endpoint just below the midpoint can always be chosen coprime
to the length, with eleven exceptions to the distance bound. -/
private theorem middle {m : ℕ} (lo : 2≤m) :
    ∃ j : ℕ, 0<j ∧ j<m ∧ 2*j≤m+1 ∧ j.Coprime m ∧
      (200*m≤200*j+112*m ∨ (m,j)∈exceptions) := by
  by_cases odd : m%2=1
  · let j := (m+1)/2
    have e : 2*j=m+1 := by unfold j; omega
    refine ⟨j,by omega,by omega,by omega,?_,Or.inl (by omega)⟩
    have a := Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left j m) 2
    rw [e] at a
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right (Nat.gcd_dvd_right j m)).mp a)
  by_cases two : m=2
  · subst m; exact ⟨1,by decide,by decide,by decide,by decide,Or.inl (by decide)⟩
  let j := if m%4=0 then m/2-1 else m/2-2
  have prop : (2*j+2=m ∨ 2*j+4=m) ∧ j%2=1 := by unfold j; split <;> omega
  have pos : 0<j := by omega
  refine ⟨j,pos,by omega,by omega,?_,?_⟩
  · have a := Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left j m) 2
    have b := Nat.gcd_dvd_right j m
    have dv : Nat.gcd j m ∣ 4 := by
      rcases prop.1 with h|h
      · conv_rhs at b => rw [←h]
        exact dvd_trans ((Nat.dvd_add_right a).mp b) (by decide : 2∣4)
      conv_rhs at b => rw [←h]
      exact (Nat.dvd_add_right a).mp b
    have ne : ¬2∣Nat.gcd j m := fun h => (show ¬2∣j by omega) (h.trans (Nat.gcd_dvd_left _ _))
    have small := Nat.le_of_dvd (by decide : 0<4) dv
    change Nat.gcd j m=1
    generalize Nat.gcd j m = g at dv ne small ⊢
    interval_cases g <;> first | rfl | contradiction
  by_cases small : m≤30
  · have tab : ∀ t∈Finset.Icc 3 30, t%2≠1 →
        let i := if t%4=0 then t/2-1 else t/2-2
        200*t≤200*i+112*t ∨ (t,i)∈exceptions := by decide +kernel
    exact tab m (Finset.mem_Icc.mpr ⟨by omega,small⟩) odd
  left
  unfold j
  split <;> omega

def Far (N c : ℕ) (W : Finset (Finset ℤ)) : Prop :=
  ∀ Q∈W, ∃ u v : ℤ, Q={u,v} ∧ (c:ℤ)<u ∧ v≤N ∧ 112*(N:ℤ)<200*(v-u)

def run (N c k m j : ℕ) :=
  (Finset.Ioc (k/(m-j)) ((N-c)/m)).image fun d =>
    ({((c+j*d:ℕ):ℤ),((c+m*d:ℕ):ℤ)} : Finset ℤ)

def holes (N c k : ℕ) :=
  exceptions.biUnion fun p => run N c k p.1 p.2

private theorem code {N c k m j d : ℕ} (lo : j<m) (top : c+m*d≤N)
    (distance : k<(m-j)*d) :
    ({((c+j*d:ℕ):ℤ),((c+m*d:ℕ):ℤ)} : Finset ℤ) ∈ run N c k m j := by
  apply Finset.mem_image.mpr
  refine ⟨d,Finset.mem_Ioc.mpr ⟨?_,?_⟩,rfl⟩
  · rw [Nat.div_lt_iff_lt_mul (by omega : 0<m-j),mul_comm d]
    exact distance
  rw [Nat.le_div_iff_mul_le (by omega : 0<m),mul_comm]
  omega

/-- Choose the first failure of completion at the right neighbour.
The predecessor and the failed point cannot themselves be a reserved
pair: the corresponding interval would have to meet the member. -/
theorem witness {N c k : ℕ} {S : Finset ℤ} {W : Finset (Finset ℤ)}
    (hi : 16≤N) (hc : (c:ℤ)∈S) (bad : ¬IsAP S) (far : Far N c W)
    (wide : ∀ u v : ℤ, u<v → ({u,v}:Finset ℤ)∈W → (k:ℤ)<v-u)
    (hit : ∀ u v : ℤ, u<v → ({u,v}:Finset ℤ)∈W → ∃ x∈S, u<x ∧ x<v) :
    ∃ Q, IntrinsicPair (c:ℤ) S Q ∧ Q∉W \ holes N c k := by
  by_contra no
  have corner (Q) (hq : IntrinsicPair (c:ℤ) S Q) : Q∈W \ holes N c k :=
    Classical.byContradiction fun miss => no ⟨Q,hq,miss⟩
  have side (Q) (hq : IntrinsicPair (c:ℤ) S Q) :
      ExteriorPair (c:ℤ) ((N:ℤ)/2) ((N:ℤ)/2) Q := by
    obtain ⟨u,v,e,p,q,r⟩ := far Q (Finset.mem_sdiff.mp (corner Q hq)).1
    exact ⟨u,v,e,p,by omega,by omega⟩
  have least := all_intrinsic_exterior_minimum hc bad le_rfl side
  obtain ⟨a,ha,ca,near⟩ := actual_right_neighbor hc bad least
  let B := S.filter fun v => ∃ y, CompletionAt (c:ℤ) a v y ∧ y∉S
  have nz : B.Nonempty := by
    by_contra none
    apply bad (closed_at_right_neighbor_isAP hc ha ca near ?_)
    intro v hv y hy
    by_contra miss
    exact none ⟨v,Finset.mem_filter.mpr ⟨hv,y,hy,miss⟩⟩
  let v := B.min' nz
  obtain ⟨hv,y,hy,gap⟩ := Finset.mem_filter.mp (show v∈B from Finset.min'_mem B nz)
  have av : a<v := by
    by_contra! le
    have mem : v∈({(c:ℤ),a}:Finset ℤ) := by
      simp only [Finset.mem_insert,Finset.mem_singleton]
      by_cases t : (c:ℤ)<v
      · have := near v hv t; omega
      have := least v hv; omega
    have := completionAt_least (pair_isAP (c:ℤ) a) (by simp) (by simp) mem hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at this
    rcases this with rfl|rfl <;> contradiction
  have pair := intrinsic_pair_of_completion_gap ha hv ca.ne' (ca.trans av).ne' av.ne hy gap
  obtain ⟨u',v',eq,_,vn,_⟩ := far _ (Finset.mem_sdiff.mp (corner _ pair)).1
  have vN : v≤N := by have := ordered_pair_injective av (by omega : u'<v') eq; omega
  let P := S.filter fun z => z<v
  have pa : a∈P := Finset.mem_filter.mpr ⟨ha,av⟩
  let z := P.max' ⟨a,pa⟩
  obtain ⟨hz,zv⟩ := Finset.mem_filter.mp (show z∈P from Finset.max'_mem P _)
  have az : a≤z := Finset.le_max' P a pa
  have none (x) (hx : x∈S) : ¬(z<x ∧ x<v) :=
    fun h => not_le_of_gt h.1 (Finset.le_max' P x (Finset.mem_filter.mpr ⟨hx,h.2⟩))
  have ok : ¬IntrinsicPair (c:ℤ) S {z,v} := by
    intro h
    obtain ⟨x,hx,m⟩ := hit z v zv (Finset.mem_sdiff.mp (corner _ h)).1
    exact none x hx m
  have half : (c:ℤ)+v≤2*z := le_of_not_gt fun h =>
    ok (distant_consecutive_intrinsic hc hz hv (by omega) zv none h)
  let d := (a-c).natAbs
  have dc : (d:ℤ)=a-c := Int.natAbs_of_nonneg (by omega)
  have pos : 0<d := by omega
  have initial (x) (hx : x∈S) (xv : x<v) :
      (d:ℤ)∣x-c ∧ ∀ w, (c:ℤ)≤w → w≤x → (d:ℤ)∣w-c → w∈S := by
    apply right_neighbor_fill ha ca near
    intro w hw
    by_contra miss
    exact not_le_of_gt xv (Finset.min'_le B x (Finset.mem_filter.mpr ⟨hx,w,hw,miss⟩))
  let g := Int.gcd (z-c) (v-c)
  have gp : 0<g := Int.gcd_pos_of_ne_zero_left _ (by omega)
  have gz : (g:ℤ)≤z-c := by
    have : g≤(z-c).natAbs := Int.gcd_le_natAbs_left _ (by omega)
    omega
  have gs : (c:ℤ)+g∈S := by
    by_contra miss
    apply ok (intrinsic_pair_of_completion_gap hz hv (by omega) (by omega) zv.ne _ miss)
    unfold CompletionAt Completion
    refine ⟨by omega,by omega,?_⟩
    change (g:ℤ)∣(c:ℤ)+g-c
    simp
  have dv : (d:ℤ)∣v-c :=
    (show (d:ℤ)∣g by simpa using (initial _ gs (by omega)).1).trans (Int.gcd_dvd_right _ _)
  obtain ⟨m,vm⟩ := nat_grid_index pos (by omega : (c:ℤ)≤v) dv
  have top : c+m*d≤N := by exact_mod_cast (vm.symm.le.trans vN)
  have lo : 2≤m := by
    by_contra! small
    rcases (show m=0 ∨ m=1 by omega) with rfl|rfl <;> simp at vm <;> omega
  obtain ⟨j,jp,jm,jh,cop,cases⟩ := middle lo
  obtain ⟨b,zb⟩ := nat_grid_index pos (by omega : (c:ℤ)≤z) (initial z hz zv).1
  have mb : m≤2*b := by
    apply le_of_mul_le_mul_right _ pos
    exact_mod_cast (show (m:ℤ)*d ≤ 2*b*(d:ℤ) by rw [mul_assoc]; omega)
  let u : ℤ := c+(j:ℤ)*d
  have uz : u≤z := by
    have mul := Nat.mul_le_mul_right d (show j≤b by omega)
    rw [zb]
    exact add_le_add_right (by exact_mod_cast mul) _
  have cu : (c:ℤ)<u := lt_add_of_pos_right _ (by positivity)
  have hu := (initial z hz zv).2 u cu.le uz (by simp [u])
  have aeq : a=(c:ℤ)+1*(d:ℤ) := by omega
  have same : Int.gcd (u-c) (v-c)=Int.gcd (a-c) (v-c) := by
    rw [vm,aeq]
    exact (coprime_grid_gcd (c:ℤ) d j m cop).trans (coprime_grid_gcd (c:ℤ) d 1 m (by simp)).symm
  have cover : CompletionAt (c:ℤ) u v y := by
    unfold CompletionAt Completion at hy ⊢
    rw [same]
    exact ⟨by omega,by omega,hy.2.2⟩
  have other := intrinsic_pair_of_completion_gap hu hv cu.ne' (ca.trans av).ne' (uz.trans_lt zv).ne cover gap
  obtain ⟨mem,out⟩ := Finset.mem_sdiff.mp (corner _ other)
  obtain ⟨p,q,e,_,_,len⟩ := far _ mem
  have dist : 112*N<200*((m-j)*d) ∧ k<(m-j)*d := by
    have more := wide u v (uz.trans_lt zv) mem
    have := ordered_pair_injective (uz.trans_lt zv) (by omega : p<q) e
    rw [Nat.sub_mul]
    have mul : (j:ℤ)*d≤(m:ℤ)*d := by exact_mod_cast Nat.mul_le_mul_right d jm.le
    unfold u at this
    omega
  apply out
  have eq : ({u,v}:Finset ℤ)={((c+j*d:ℕ):ℤ),((c+m*d:ℕ):ℤ)} := by
    rw [vm]
    simp [u]
  rw [eq]
  have member := code jm top dist.2
  rcases cases with h|h
  · have h' := Nat.mul_le_mul_right d h
    simp only [Nat.add_mul,Nat.mul_assoc] at h'
    rw [Nat.sub_mul] at dist
    omega
  exact Finset.mem_biUnion.mpr ⟨(m,j),h,member⟩

end JSP233.GradeGap
