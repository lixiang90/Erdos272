module

public import Erdos272.Counting.N1200.DescentTrace
public import Erdos272.Arithmetic.N850.ChainFee
public import Erdos272.Counting.N850.ChainFault

@[expose] public section
namespace JSP233.ChainTrace
open StarCompletion APGeometry APCount41 SourceBridge208 EdgeWindow
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

def length (x y : ℤ) (b : Bool) : ℕ := if b then (949-y).toNat else (x-1).toNat
def target (x y : ℤ) (t : ℕ) (b : Bool) (i : ℕ) := if b then y+↑(t*i) else x-↑(t*i)
def runs (x y : ℤ) (t : ℕ) (S : Finset ℤ) (b : Bool) :=
  (Finset.Icc 1 (length x y b/t)).filter fun i => Reach x (target x y t b i) t S
def count (x y : ℤ) (t : ℕ) (S : Finset ℤ) (b : Bool) := min 5 (runs x y t S b).card
def paid (x y : ℤ) (t p : ℕ) (S : Finset ℤ) (b : Bool) :=
  if Break x y S t p b then count x y t S b else 0

def cost (x y : ℤ) (g q : ℕ) (S : Finset ℤ) :=
  (if Fault x y g S (g/q) then 5 else 0) +
  ∑ p∈q.primeFactors,(paid x y (g/q*p) p S true+paid x y (g/q*p) p S false)

def sites (x y : ℤ) (t p : ℕ) (S : Finset ℤ) (b : Bool) : Finset ℤ :=
  if Break x y S t p b then
    (runs x y t S b).image (target x y t b)
  else ∅

private theorem site_count (x y : ℤ) (t p : ℕ) (S : Finset ℤ) (b : Bool) :
    min 5 (sites x y t p S b).card≤paid x y t p S b := by
  unfold sites paid
  split
  · exact min_le_min_left 5 Finset.card_image_le
  simp

private theorem slot {t : ℕ} {z : ℤ} {n : ℕ} (tp : 0<t)
    (pos : 0<z) (upper : z.toNat≤n) (div : (t:ℤ)∣z) :
    ∃ i∈Finset.Icc 1 (n/t), z=↑(t*i) := by
  have e : (z.toNat:ℤ)=z := by omega
  have d : t∣z.toNat := by rw [←e] at div;exact_mod_cast div
  obtain ⟨i,eq⟩ := d
  refine ⟨i,Finset.mem_Icc.mpr ⟨?_,(Nat.le_div_iff_mul_le tp).mpr ?_⟩,?_⟩
  · by_contra! h
    rw [show i=0 by omega,Nat.mul_zero] at eq
    omega
  · rw [Nat.mul_comm,←eq]; exact upper
  · rw [←eq,e]

private theorem endpoint {x y z : ℤ} {g t p : ℕ} {S : Finset ℤ}
    (gap : y-x=(g:ℤ)) (gp : 0<g) (tg : t∣g) (ground : z∈Ground 949)
    (div : (t:ℤ)∣z-x) (reach : Reach x z t S) (ev : Break x y S t p (decide (x≤z)))
    (out : z<x ∨ y<z) : z∈sites x y t p S (decide (x≤z)) := by
  unfold sites
  rw [ite_eq_left ev]
  have tp := Nat.pos_of_dvd_of_pos tg gp
  have := (mem_ground 949 z).mp ground
  rcases out with low|hi
  · obtain ⟨i,h,e⟩ := slot (n:=(x-1).toNat) tp (sub_pos.mpr low) (by omega)
      (by rw [←neg_sub];exact dvd_neg.mpr div)
    have b : decide (x≤z)=false := by simp [not_le.mpr low]
    rw [b]
    have eq : target x y t false i=z := by simp only [target,Bool.false_eq_true,ite_false];omega
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨h,by rw [eq];exact reach⟩,eq⟩
  · have dvd : (t:ℤ)∣y-x := by rw [gap];exact_mod_cast tg
    obtain ⟨i,h,e⟩ := slot (n:=(949-y).toNat) tp (sub_pos.mpr hi) (by omega)
      (by rw [show z-y=z-x-(y-x) by omega];exact dvd_sub div dvd)
    have b : decide (x≤z)=true := decide_eq_true (by omega)
    rw [b]
    have eq : target x y t true i=z := by simp only [target,ite_true];omega
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨h,by rw [eq];exact reach⟩,eq⟩

private theorem merge {A B : Finset ℤ} :
    min 5 (A∪B).card≤min 5 A.card+min 5 B.card := by
  have := Finset.card_union_le A B
  omega

private theorem together {ι : Type} (I : Finset ι) (D : ι → Finset ℤ) :
    min 5 (I.biUnion D).card≤∑ i∈I,min 5 (D i).card := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I fresh ih =>
    rw [Finset.biUnion_insert,Finset.sum_insert fresh]
    exact merge.trans (Nat.add_le_add le_rfl ih)

private theorem some_break {x y z : ℤ} {b d g : ℕ} {S : Finset ℤ} (gp : 0<g)
    (mid : Reach x y b S) (bd : b∣d) (dg : d∣g)
    (div : (d:ℤ)∣z-x) (good : Reach x z d S) (bad : ¬Reach x z b S) :
    ∃ t∈g.divisors, ∃ p∈t.primeFactors, (t:ℤ)∣z-x ∧ Reach x z t S ∧ Break x y S t p (decide (x≤z)) := by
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
  refine ⟨t,tg,p,Nat.mem_primeFactors.mpr ⟨pr,pt,tp.ne'⟩,dvd_trans (by exact_mod_cast td : (t:ℤ)∣d) div,ok,mid.mono sub,z,rfl,?_,ok,?_⟩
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

/-- Every point beyond the maximal filled segment either gives a missing
gcd, or occurs in a short exterior progression attached to a failed edge. -/
theorem allocation {x y : ℤ} {g : ℕ} {S : Finset ℤ}
    (gap : y-x=(g:ℤ)) (gp : 0<g) (sub : S⊆Ground 949) (hx : x∈S)
    (seen : ∀ z∈S,∃ d, Contains x y g S d ∧ (d:ℤ)∣z-x ∧ Reach x z d S) :
    min 5 (Defect S)≤∑ q∈g.divisors,cost x y g q S := by
  classical
  obtain ⟨i,hi,_⟩ := seen x hx
  let A := g.divisors.filter fun d => Reach x y d S
  have mem : i∈A := Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hi.1,gp.ne'⟩,hi.2⟩
  obtain ⟨b,hb,least⟩ := Finset.exists_min_image A id ⟨i,mem⟩
  obtain ⟨bg,mid⟩ := Finset.mem_filter.mp hb
  have bd := Nat.dvd_of_mem_divisors bg
  have bp := Nat.pos_of_dvd_of_pos bd gp
  by_cases impure : ∃ t∈g.divisors, Missing x y g S t
  · obtain ⟨t,ht,w⟩ := impure
    have div := Nat.dvd_of_mem_divisors ht
    obtain ⟨k,h,free,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd
      (Nat.pos_of_dvd_of_pos div gp).ne' 2 (by decide)
    have hd : h∣g := dvd_trans (by rw [eq];exact dvd_mul_left _ _ : h∣t) div
    have fail : Fault x y g S h := ⟨free,k,eq ▸ w⟩
    have mem := Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd,gp.ne'⟩
    apply le_trans _ (Finset.single_le_sum (f:=fun q => cost x y g q S) (fun _ _ => Nat.zero_le _) mem)
    unfold cost
    rw [Nat.div_div_self hd gp.ne',ite_eq_left fail]
    omega
  have divides (d) (h : Contains x y g S d) : b∣d := by
    have gd := Nat.gcd_dvd_left b d
    have mem := Nat.mem_divisors.mpr ⟨dvd_trans gd bd,gp.ne'⟩
    have good : Reach x y (Nat.gcd b d) S := by
      by_contra no
      exact impure ⟨_,mem,no,b,d,⟨bd,mid⟩,h,rfl⟩
    have small : b≤Nat.gcd b d := least _ (Finset.mem_filter.mpr ⟨mem,good⟩)
    exact dvd_trans (dvd_of_eq (le_antisymm small (Nat.le_of_dvd bp gd))) (Nat.gcd_dvd_right b d)
  let U := S.filter (fun z => Reach x z b S)
  have ux : x∈U := Finset.mem_filter.mpr ⟨hx,fun w l u _ => by rwa [show w=x by omega]⟩
  have ap : IsAP U := by
    apply complete ux bp
    · intro z hz
      obtain ⟨d,h,div,_⟩ := seen z (Finset.mem_filter.mp hz).1
      exact dvd_trans (by exact_mod_cast divides d h : (b:ℤ)∣d) div
    intro z hz w l u dv
    have fill := (Finset.mem_filter.mp hz).2
    exact Finset.mem_filter.mpr ⟨fill w l u dv,fun r a c => fill r (by omega) (by omega)⟩
  let E (q p : ℕ) := sites x y (g/q*p) p S true∪sites x y (g/q*p) p S false
  let V (q : ℕ) := q.primeFactors.biUnion (E q)
  have cover : S\U⊆g.divisors.biUnion V := by
    intro z hz
    obtain ⟨zs,zu⟩ := Finset.mem_sdiff.mp hz
    have no : ¬Reach x z b S := fun h => zu (Finset.mem_filter.mpr ⟨zs,h⟩)
    obtain ⟨d,h,div,good⟩ := seen z zs
    obtain ⟨t,tg,p,pt,tz,run,br⟩ := some_break gp mid (divides d h) h.1 div good no
    have out : z<x ∨ y<z := by
      by_contra! a
      exact no (fun w l u => mid w (by omega) (by omega))
    have zmem := endpoint gap gp (Nat.dvd_of_mem_divisors tg) (sub zs) tz run br out
    obtain ⟨q,hq,hp,eq⟩ := PrimitiveWindow.reindex gp tg pt
    refine Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_biUnion.mpr ⟨p,hp,?_⟩⟩
    unfold E
    rw [eq]
    cases e : decide (x≤z) <;> rw [e] at zmem
    · exact Finset.mem_union_right _ zmem
    · exact Finset.mem_union_left _ zmem
  have inc : U⊆S := Finset.filter_subset _ _
  have cap : Defect S≤(S\U).card := by
    rw [Finset.card_sdiff_of_subset inc]
    exact Nat.sub_le_sub_left (AP_card_le_max ap inc) _
  apply (min_le_min_left 5 (cap.trans (Finset.card_le_card cover))).trans
  apply (together _ _).trans
  apply Finset.sum_le_sum
  intro q _
  apply (together _ _).trans
  unfold cost
  apply le_trans _ (Nat.le_add_left _ _)
  exact Finset.sum_le_sum (fun p _ => merge.trans (Nat.add_le_add (site_count ..) (site_count ..)))

#print axioms allocation
end
end JSP233.ChainTrace
