module

public import Erdos272.Retention.N1310.Dual1310Steps
public import Erdos272.Retention.N1120.JointEven
public import Erdos272.Retention.N900.ReachHead

@[expose] public section
namespace JSP233.ReachExterior
open Dual1310Window (loss delta floors)
open Dual1310Divisor (total)
set_option maxHeartbeats 1300000
open StarCompletion APGeometry APCount41 HarmonicAbel29
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

/-- Adjoin the unused left endpoint c to the endpoint image before
counting residues. The resulting extra point cancels the rounding term. -/
private theorem rectangle {N c R d : ℕ} {F : Finset (Finset ℤ)}
    (cr : c<R) (pd : 0<d) (root : (c:ℤ)∈Ground N) (law : Legal (Ground N) F)
    (through : ∀ S∈F,(c:ℤ)∈S) (step : ∀ S∈F,∃ p,APAt (d:ℤ) p S)
    (ends : ∀ S∈F,Low S≠(c:ℤ) ∧ (R:ℤ)≤High S) :
    F.card≤(c/d)*((N-c)/d-(R-c-1)/d) := by
  let lo := fun S => (Low S).toNat
  let hi := fun S => (High S).toNat
  let A := F.image lo
  let B := F.image hi
  have ne (S) (hs : S∈F) : S.Nonempty := ⟨_,through S hs⟩
  have left (S) (hs : S∈F) : 1≤lo S ∧ lo S<c ∧ (lo S:ℤ)=Low S := by
    have a := (mem_ground N _).mp (law.1 S hs (low_spec (ne S hs)).1)
    have b := (low_spec (ne S hs)).2 _ (through S hs)
    have e := (ends S hs).1
    dsimp [lo]; omega
  have right (S) (hs : S∈F) : R≤hi S ∧ hi S≤N ∧ (hi S:ℤ)=High S := by
    have a := (mem_ground N _).mp (law.1 S hs (high_spec (ne S hs)).1)
    have e := (ends S hs).2
    dsimp [hi]; omega
  have ca : A.card≤c/d := by
    have count : (insert c A).card≤(c-1)/d+1 := by
      apply APExterior50.actual_residue_interval_card (a:=c) (u:=1) (v:=c)
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl|m
        · have := (mem_ground N _).mp root
          exact Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩
        obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp m
        exact Finset.mem_Icc.mpr ⟨(left S hs).1,(left S hs).2.1.le⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl|m
        · exact Nat.ModEq.refl _
        obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp m
        obtain ⟨_,p⟩ := step S hs
        apply Nat.modEq_of_dvd
        rw [(left S hs).2.2]
        exact apAt_dvd_sub p (through S hs) (low_spec (ne S hs)).1
    have absent : c∉A := by
      intro m
      obtain ⟨S,hs,eq⟩ := Finset.mem_image.mp m
      exact (left S hs).2.1.ne eq
    rw [Finset.card_insert_of_notMem absent] at count
    exact (Nat.le_of_succ_le_succ count).trans (Nat.div_le_div_right (Nat.sub_le c 1))
  have cb : B.card≤(N-c)/d-(R-c-1)/d := by
    let index (x : ℕ) := (x-c)/d
    have point (x : ℕ) (hx : x∈B) : R≤x ∧ x≤N ∧ index x*d=x-c := by
      obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨lo,up,h⟩ := right S hs
      obtain ⟨_,p⟩ := step S hs
      have dv : (d:ℤ) ∣ ((hi S-c:ℕ):ℤ) := by
        rw [Nat.cast_sub (by omega : c≤hi S),h]
        exact apAt_dvd_sub p (through S hs) (high_spec (ne S hs)).1
      exact ⟨lo,up,Nat.div_mul_cancel (by exact_mod_cast dv)⟩
    have into : Set.MapsTo index B (Finset.Ioc ((R-c-1)/d) ((N-c)/d)) := by
      intro x hx
      obtain ⟨rx,xn,eq⟩ := point x hx
      exact Finset.mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul pd).mpr (by omega),
        (Nat.le_div_iff_mul_le pd).mpr (by omega)⟩
    have inj : Set.InjOn index (↑B : Set ℕ) := by
      intro x hx y hy h
      have e := point x hx
      rw [h] at e
      have := point y hy
      omega
    simpa only [Nat.card_Ioc] using Finset.card_le_card_of_injOn index into inj
  let f (S) := (lo S,hi S)
  have into : Set.MapsTo f F (A.product B) := fun S hs =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem lo hs,Finset.mem_image_of_mem hi hs⟩
  have inj : Set.InjOn f (↑F : Set (Finset ℤ)) := by
    intro S hs T ht eq
    have l : lo S=lo T := congrArg Prod.fst eq
    have h : hi S=hi T := congrArg Prod.snd eq
    obtain ⟨_,p⟩ := step S hs
    obtain ⟨_,q⟩ := step T ht
    exact same_step_equal_of_endpoints (ne S hs) (ne T ht) p q
      (by rw [←(left S hs).2.2,←(left T ht).2.2,l])
      (by rw [←(right S hs).2.2,←(right T ht).2.2,h])
  exact (Finset.card_le_card_of_injOn f into inj).trans
    ((Finset.card_product A B).le.trans (Nat.mul_le_mul ca cb))

open JointEven (Saving)

private def evenTail := (Finset.Icc 6 800).image (fun i : ℕ => 2*i)

private theorem evenStep {d : ℕ} (hd : d∈evenTail) : 11<d ∧ d≤1600 ∧ 2∣d := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hd
  have := Finset.mem_Icc.mp hi
  omega

private theorem half_sum (n : ℕ) (hi : n<1160) :
    (∑ d∈evenTail, ((n/d:ℕ):ℝ)/d) = total 5 (n/2)/2 := by
  rw [evenTail,Finset.sum_image (by intro x hx y hy he; dsimp at he; omega),total]
  have eq : (∑ d∈Finset.Icc (5+1) 1600, ((n/2/d:ℕ):ℝ)/d) =
      ∑ d∈Finset.Icc 6 800, ((n/2/d:ℕ):ℝ)/d := by
    symm
    apply Finset.sum_subset
    · intro i hi; exact Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hi; omega)
    intro i hi' no
    have h : n/2 < i := by simp only [Finset.mem_Icc] at hi' no; omega
    rw [Nat.div_eq_of_lt h,Nat.cast_zero,zero_div]
  rw [eq,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d _
  rw [Nat.div_div_eq_div_mul,Nat.cast_mul,Nat.cast_ofNat,div_div, mul_comm (d:ℝ)]

private theorem gain {m a b : ℕ} {p : ℝ} (s : Saving m p) (lo : 110≤a) (ab : a<b) (hi : b<1160) :
    ∃ D : Finset ℕ, (∀ d∈D, m<d ∧ d≤1600 ∧ 2∣d) ∧
      p*((b:ℝ)-a-1)≤(∑ d∈D,delta a b d)+94/100 := by
  have len : 0≤(b:ℝ)-a-1 := by
    linarith only [show (a:ℝ)+1≤b by exact_mod_cast ab]
  rcases s with ⟨D,good,saving,tax⟩|full
  · refine ⟨D,fun d hd => by have := good d hd; omega,?_⟩
    have diff := Finset.sum_le_sum (s:=D) (fun d hd =>
      (abs_le.mp (floors (a:=a) (b:=b) (show 0<d by have := good d hd; omega))).1)
    rw [Finset.sum_sub_distrib,Finset.sum_neg_distrib,←Finset.mul_sum] at diff
    linarith only [diff,mul_le_mul_of_nonneg_left saving len,tax]
  have h : 45/1000*((b:ℝ)-a-1)≤(∑ d∈evenTail,delta a b d)+62/100 := by
    unfold delta
    rw [Finset.sum_sub_distrib,half_sum b hi,half_sum a (by omega)]
    linarith only [JointDivisor.half lo ab hi]
  rcases full with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨evenTail,fun _ hd => evenStep hd,by linarith only [h]⟩
  refine ⟨insert 8 (insert 10 evenTail),?_,?_⟩
  · intro d hd
    simp only [Finset.mem_insert] at hd
    rcases hd with rfl|rfl|h'
    · decide
    · decide
    have := evenStep h'
    omega
  have miss (d : ℕ) (hd : d≤11) : d∉evenTail := fun h => (not_lt.mpr hd) (evenStep h).1
  rw [Finset.sum_insert (by simp [miss 8 (by decide)]),Finset.sum_insert (miss 10 (by decide))]
  have x := (abs_le.mp (floors (a:=a) (b:=b) (by decide : 0<8))).1
  have y := (abs_le.mp (floors (a:=a) (b:=b) (by decide : 0<10))).1
  norm_num only [Nat.cast_ofNat] at x y
  linarith only [x,y,h,len]

def tax (p y : ℝ) : ℝ := loss p + if y=0 then 0 else if p=0 then 54/100 else 37/100

def Third (m : ℕ) (p y : ℝ) : Prop :=
  ∃ D : Finset ℕ, (∀ d∈D, m<d ∧ d≤1600 ∧ 3∣d ∧ (p=0 ∨ ¬2∣d)) ∧
    y≤∑ d∈D, (1:ℝ)/(d:ℝ)^2 ∧
    (∑ d∈D, (1:ℝ)/(d:ℝ))≤ if p=0 then 54/100 else 37/100

theorem third11_0 : Third 11 (0/1000) (25/1000) := by
  refine ⟨{12,15,18,21,24,27,30,33,36,39,42,45,48,51},?_,by norm_num⟩
  intro d hd
  have good : ∀ d∈({12,15,18,21,24,27,30,33,36,39,42,45,48,51} : Finset ℕ), 11<d ∧ d≤1600 ∧ 3∣d := by decide
  have h := good d hd
  exact ⟨h.1,h.2.1,h.2.2,.inl (by norm_num)⟩

theorem third11_45 : Third 11 (45/1000) (12/1000) := by
  refine ⟨{15,21,27,33,39,45,51,57,63,69,75,81,87,93,99,105},?_,by norm_num⟩
  intro d hd
  have good : ∀ d∈({15,21,27,33,39,45,51,57,63,69,75,81,87,93,99,105} : Finset ℕ), 11<d ∧ d≤1600 ∧ 3∣d ∧ ¬2∣d := by decide
  have h := good d hd
  exact ⟨h.1,h.2.1,h.2.2.1,.inr h.2.2.2⟩

theorem third6_0 : Third 6 (0/1000) (34/1000) := by
  refine ⟨{9,12,15,18,21,24,27,30,33},?_,by norm_num⟩
  intro d hd
  have good : ∀ d∈({9,12,15,18,21,24,27,30,33} : Finset ℕ), 6<d ∧ d≤1600 ∧ 3∣d := by decide
  have h := good d hd
  exact ⟨h.1,h.2.1,h.2.2,.inl (by norm_num)⟩

theorem third6_70 : Third 6 (70/1000) (22/1000) := by
  refine ⟨{9,15,21,27,33,39},?_,by norm_num⟩
  intro d hd
  have good : ∀ d∈({9,15,21,27,33,39} : Finset ℕ), 6<d ∧ d≤1600 ∧ 3∣d ∧ ¬2∣d := by decide
  have h := good d hd
  exact ⟨h.1,h.2.1,h.2.2.1,.inr h.2.2.2⟩

theorem third4_0 : Third 4 (0/1000) (56/1000) := by
  refine ⟨{6,9,12,15,18,21},?_,by norm_num⟩
  intro d hd
  have good : ∀ d∈({6,9,12,15,18,21} : Finset ℕ), 4<d ∧ d≤1600 ∧ 3∣d := by decide
  have h := good d hd
  exact ⟨h.1,h.2.1,h.2.2,.inl (by norm_num)⟩

theorem third4_70 : Third 4 (70/1000) (22/1000) := by
  refine ⟨{9,15,21,27,33,39},?_,by norm_num⟩
  intro d hd
  have good : ∀ d∈({9,15,21,27,33,39} : Finset ℕ), 4<d ∧ d≤1600 ∧ 3∣d ∧ ¬2∣d := by decide
  have h := good d hd
  exact ⟨h.1,h.2.1,h.2.2.1,.inr h.2.2.2⟩

theorem third3_0 : Third 3 (0/1000) (56/1000) := by
  refine ⟨{6,9,12,15,18,21},?_,by norm_num⟩
  intro d hd
  have good : ∀ d∈({6,9,12,15,18,21} : Finset ℕ), 3<d ∧ d≤1600 ∧ 3∣d := by decide
  have h := good d hd
  exact ⟨h.1,h.2.1,h.2.2,.inl (by norm_num)⟩

theorem third3_120 : Third 3 (120/1000) (22/1000) := by
  refine ⟨{9,15,21,27,33,39},?_,by norm_num⟩
  intro d hd
  have good : ∀ d∈({9,15,21,27,33,39} : Finset ℕ), 3<d ∧ d≤1600 ∧ 3∣d ∧ ¬2∣d := by decide
  have h := good d hd
  exact ⟨h.1,h.2.1,h.2.2.1,.inr h.2.2.2⟩

/-- In the absence of rooted multiples of two or three remove the
corresponding steps. Use odd multiples of three when both savings apply. -/
private theorem rebate {a b m : ℕ} {p y : ℝ} {F : Finset (Finset ℤ)}
    (gap : p=0 ∨ (Saving m p ∧ ∀ S∈F, ¬2∣Step S))
    (alt : y=0 ∨ (Third m p y ∧ ∀ S∈F, ¬3∣Step S))
    (lo : 110≤a) (ab : a<b) (hi : b<1160) :
    ∃ D : Finset ℕ, (∀ d∈D, m<d ∧ d≤1600 ∧ ∀ S∈F, Step S≠d) ∧
      (p+y)*((b:ℝ)-a-1)≤(∑ d∈D,delta a b d)+tax p y := by
  have left : ∃ D : Finset ℕ, (∀ d∈D, m<d ∧ d≤1600 ∧ 2∣d ∧ ∀ S∈F, Step S≠d) ∧
      (p=0 → D=∅) ∧ p*((b:ℝ)-a-1)≤(∑ d∈D,delta a b d)+loss p := by
    by_cases z : p=0
    · exact ⟨∅,by simp [z,loss]⟩
    obtain ⟨s,no⟩ := gap.resolve_left z
    obtain ⟨D,good,saving⟩ := gain s lo ab hi
    refine ⟨D,fun d hd => ⟨(good d hd).1,(good d hd).2.1,(good d hd).2.2,?_⟩,by simp [z],by simpa [loss,z] using saving⟩
    exact fun S hs h => no S hs (h.symm ▸ (good d hd).2.2)
  obtain ⟨D,d,e,u⟩ := left
  by_cases zero : y=0
  · exact ⟨D,fun i hi => ⟨(d i hi).1,(d i hi).2.1,(d i hi).2.2.2⟩,by simpa [zero,tax] using u⟩
  obtain ⟨⟨E,k,v,cost⟩,no⟩ := alt.resolve_left zero
  have dis : Disjoint D E := by
    apply Finset.disjoint_left.mpr
    intro i hd he
    rcases (k i he).2.2.2 with z|n
    · simp [e z] at hd
    exact n (d i hd).2.2.1
  refine ⟨D∪E,?_,?_⟩
  · intro i h
    rcases Finset.mem_union.mp h with hd|he
    · exact ⟨(d i hd).1,(d i hd).2.1,(d i hd).2.2.2⟩
    exact ⟨(k i he).1,(k i he).2.1,fun S hs h => no S hs (h.symm ▸ (k i he).2.2.1)⟩
  have diff := Finset.sum_le_sum (s:=E) (fun i h =>
      (abs_le.mp (floors (a:=a) (b:=b) (show 0 < i by have := k i h; omega))).1)
  rw [Finset.sum_sub_distrib,Finset.sum_neg_distrib,←Finset.mul_sum] at diff
  have len : 0≤(b:ℝ)-a-1 := by linarith only [show (a:ℝ)+1≤b by exact_mod_cast ab]
  rw [tax,ite_eq_right zero,Finset.sum_union dis]
  linarith only [u,diff,mul_le_mul_of_nonneg_left v len,cost]

theorem exterior {N c R m : ℕ} {F : Finset (Finset ℤ)} {p y : ℝ}
    (gap : p=0 ∨ (Saving m p ∧ ∀ S∈F, ¬2∣Step S))
    (alt : y=0 ∨ (Third m p y ∧ ∀ S∈F, ¬3∣Step S))
    (root : (c:ℤ)∈Ground N) (cr : c<R) (rn : R≤N) (hi : N<1160) (wide : 110≤R-c-1) (law : Legal (Ground N) F)
    (ap : ∀ S∈F, IsAP S) (through : ∀ S∈F,(c:ℤ)∈S)
    (steps : ∀ S∈F,m+1≤Step S)
    (ends : ∀ S∈F,Low S≠(c:ℤ) ∧ (R:ℤ)≤High S) :
    (F.card:ℝ)+ (p+y)*c*((N:ℝ)-R) ≤ c*(total m (N-c)-total m (R-c-1)+tax p y) := by
  let a := R-c-1
  let b := N-c
  have len : (b:ℝ)-a-1=(N:ℝ)-R := by
    dsimp only [a,b]
    rw [Nat.cast_sub (cr.le.trans rn),Nat.cast_sub (by omega : 1≤R-c),Nat.cast_sub cr.le,Nat.cast_one]
    ring
  have maps : Set.MapsTo Step F (Finset.Icc (m+1) 1600) := by
    intro S hs
    obtain ⟨_,_,p⟩ := actual_step (ap S hs)
    have le := low_spec (isAP_nonempty (ap S hs))
    have gt := lt_of_le_of_ne (le.2 _ (through S hs)) (ends S hs).1
    have low := (mem_ground N _).mp (law.1 S hs le.1)
    have b := Int.le_of_dvd (sub_pos.mpr gt) (apAt_dvd_sub p le.1 (through S hs))
    exact Finset.mem_Icc.mpr ⟨steps S hs,by omega⟩
  have each (d : ℕ) (hd : d∈Finset.Icc (m+1) 1600) :
      ((F.filter (fun S => Step S=d)).card:ℝ)≤
      (c:ℝ)*((((N-c)/d:ℕ):ℝ)/d-(((R-c-1)/d:ℕ):ℝ)/d) := by
    have pd : 0<d := by have := (Finset.mem_Icc.mp hd).1; omega
    let G := F.filter (fun S => Step S=d)
    have sub : G⊆F := Finset.filter_subset _ _
    have card := rectangle (F:=G) (d:=d) cr pd root
      ⟨fun S hs => law.1 S (sub hs),fun S hs T ht => law.2 S (sub hs) T (sub ht)⟩
      (fun S hs => through S (sub hs)) (by
        intro S hs
        obtain ⟨_,p,h⟩ := actual_step (ap S (sub hs))
        exact ⟨p,by simpa only [(Finset.mem_filter.mp hs).2] using h⟩)
      (fun S hs => ends S (sub hs))
    have bound : (G.card:ℝ)≤((c/d:ℕ):ℝ)*(((N-c)/d-(R-c-1)/d:ℕ):ℝ) := by exact_mod_cast card
    have subd : (R-c-1)/d≤(N-c)/d := Nat.div_le_div_right (by omega)
    apply (bound.trans (mul_le_mul_of_nonneg_right (Nat.cast_div_le (α:=ℝ) (m:=c) (n:=d))
      (Nat.cast_nonneg _))).trans
    rw [Nat.cast_sub subd]
    exact le_of_eq (by ring)
  let I := Finset.Icc (m+1) 1600
  have price : (∑ d∈I, (c:ℝ)*delta a b d)=c*(total m b-total m a) := by
    rw [←Finset.mul_sum]
    simp only [total,delta,Finset.sum_sub_distrib,I]
  change ∀ d∈I, ((F.filter fun S => Step S=d).card:ℝ)≤c*delta a b d at each
  obtain ⟨D,good,saving⟩ := rebate gap alt (a:=a) (b:=b) wide
    (by dsimp only [a,b]; omega) (by dsimp only [b]; omega)
  have inc : D⊆I := fun d hd => Finset.mem_Icc.mpr (by have := good d hd; omega)
  have paid (d : ℕ) (hd : d∈I) :
      ((F.filter fun S => Step S=d).card:ℝ)+(if d∈D then (c:ℝ)*delta a b d else 0)≤c*delta a b d := by
    split
    · next inside =>
      have empty : F.filter (fun S => Step S=d)=∅ := Finset.eq_empty_of_forall_notMem (by
        intro S hs
        obtain ⟨mem,st⟩ := Finset.mem_filter.mp hs
        exact (good d inside).2.2 S mem st)
      simp [empty]
    simpa using each d hd
  have sum := Finset.sum_le_sum paid
  have eq : I.filter (fun d => d∈D)=D := by
    ext d; simp only [Finset.mem_filter]; exact and_iff_right_of_imp (fun hd => inc hd)
  rw [Finset.sum_add_distrib,←Finset.sum_filter,eq,←Finset.mul_sum,←Nat.cast_sum,
    ←Finset.card_eq_sum_card_fiberwise maps,price] at sum
  have gain : (p+y)*((N:ℝ)-R)≤(∑ d∈D,delta a b d)+tax p y := by
    rw [←len]
    exact saving
  change _ ≤ c*(total m b-total m a+tax p y)
  linarith only [sum,mul_le_mul_of_nonneg_left gain (Nat.cast_nonneg (α:=ℝ) c)]

#print axioms exterior
end
end JSP233.ReachExterior
