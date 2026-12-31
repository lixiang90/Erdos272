module

public import Erdos272.Counting.N710.ShortPair
import all Erdos272.Counting.N850.ChainSites

@[expose] public section
namespace JSP233.GradeFourth
open StarCompletion APGeometry APCount41 SourceBridge208 EdgeWindow
open ChainTrace (Fault)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {n g t h p q r : ℕ} {x y z : ℤ} {S T W : Finset ℤ} {A : Finset (Finset ℤ)}

/-- Only the failed sites, not the entire coarser run. -/
structure Miss (x y : ℤ) (S : Finset ℤ) (h p : ℕ) (b : Bool) (z : ℤ) : Prop where
  mem : z∈S
  side : decide (x≤z)=b
  out : z<x ∨ y<z
  line : ((h*p:ℕ):ℤ)∣z-x
  mid : Reach x y h S
  coarse : Reach x z (h*p) S
  fail : ¬Reach x z h S

abbrev Marks := ℕ → ℕ → Bool → Finset ℤ

structure Valid (x y : ℤ) (S : Finset ℤ) (M : Marks) : Prop where
  all : ∀ h p b, ∀ z∈M h p b, Miss x y S h p b z
  few : ∀ h p b,(M h p b).card≤4
  joint : ∀ h p r b,p≠r → (M h p b).card+(M h r b).card≤4

/-- Stop at the first refinement which misses this very point. -/
private theorem missing {b d : ℕ} (gp : 0<g) (mid : Reach x y b S) (bd : b∣d) (dg : d∣g)
    (zs : z∈S) (div : (d:ℤ)∣z-x) (good : Reach x z d S) (bad : ¬Reach x z b S) :
    ∃ h∈g.divisors,∃ p∈(g/h).primeFactors, Miss x y S h p (decide (x≤z)) z := by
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
  have dv : t/p∣g := small.trans (Nat.dvd_of_mem_divisors tg)
  have eq : t/p*p=t := Nat.div_mul_cancel pt
  have pg : p∣g/(t/p) := by
    obtain ⟨u,e⟩ := Nat.dvd_of_mem_divisors tg
    have e' : g=t/p*(p*u) := by rw [←Nat.mul_assoc,eq,←e]
    rw [e',Nat.mul_div_cancel_left _ (Nat.pos_of_dvd_of_pos dv gp)]
    exact dvd_mul_right ..
  refine ⟨t/p,Nat.mem_divisors.mpr ⟨dv,gp.ne'⟩,p,Nat.mem_primeFactors.mpr
    ⟨pr,pg,(Nat.div_pos (Nat.le_of_dvd gp dv) (Nat.pos_of_dvd_of_pos dv gp)).ne'⟩,
    zs,rfl,?_,?_,mid.mono sub,?_,?_⟩
  · by_contra! a
    exact bad (fun w l u => mid w (by omega) (by omega))
  · rw [eq]
    exact dvd_trans (by exact_mod_cast td : (t:ℤ)∣d) div
  · rwa [eq]
  · intro h
    exact sm.not_ge (minimal _ (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨dv,gp.ne'⟩,sub,dvd_trans small td,h⟩))

def cost (x y : ℤ) (g h : ℕ) (S : Finset ℤ) (M : Marks) :=
  (if Fault x y g S h then 4 else 0)+
    ∑ p∈(g/h).primeFactors,((M h p true).card+(M h p false).card)

theorem mark (gp : 0<g) (hx : x∈S)
    (seen : ∀ z∈S,∃ d, Contains x y g S d ∧ (d:ℤ)∣z-x ∧ Reach x z d S) :
    ∃ M, Valid x y S M ∧ min 4 (Defect S)≤∑ h∈g.divisors,cost x y g h S M := by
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
    let M : Marks := fun _ _ _ => ∅
    refine ⟨M,by constructor <;> simp [M],?_⟩
    apply le_trans _ (Finset.single_le_sum (f:=fun t => cost x y g t S M) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨hd,gp.ne'⟩))
    unfold cost
    rw [ite_eq_left fail]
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
    apply ChainTrace.complete ux bp
    · intro z hz
      obtain ⟨d,h,div,_⟩ := seen z (Finset.mem_filter.mp hz).1
      exact dvd_trans (by exact_mod_cast divides d h : (b:ℤ)∣d) div
    intro z hz w l u dv
    have fill := (Finset.mem_filter.mp hz).2
    exact Finset.mem_filter.mpr ⟨fill w l u dv,fun r a c => fill r (by omega) (by omega)⟩
  have cap : Defect S≤(S\U).card := by
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
    exact Nat.sub_le_sub_left (AP_card_le_max ap (Finset.filter_subset _ _)) _
  obtain ⟨Y,sub,size⟩ := Finset.exists_subset_card_eq ((min_le_right 4 _).trans cap)
  have issue (z) (hz : z∈Y) :
      ∃ h∈g.divisors,∃ p∈(g/h).primeFactors,Miss x y S h p (decide (x≤z)) z := by
    obtain ⟨zs,zu⟩ := Finset.mem_sdiff.mp (sub hz)
    have no : ¬Reach x z b S := fun h => zu (Finset.mem_filter.mpr ⟨zs,h⟩)
    obtain ⟨d,h,div,good⟩ := seen z zs
    exact missing gp mid (divides d h) h.1 zs div good no
  choose! H hi P pi m using issue
  let Z := fun h p => (Y.filter fun z => H z=h).filter fun z => P z=p
  let M : Marks := fun h p b => (Z h p).filter fun z => decide (x≤z)=b
  have subY (h p b) : M h p b⊆Y := (Finset.filter_subset _ _).trans
    ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  refine ⟨M,⟨?_,?_,?_⟩,?_⟩
  · intro h p b z hz
    simp only [M,Z,Finset.mem_filter] at hz
    rw [←hz.2,←hz.1.2,←hz.1.1.2]
    exact m z hz.1.1.1
  · intro h p b
    exact (Finset.card_le_card (subY h p b)).trans (size.le.trans (min_le_left ..))
  · intro h p r b ne
    have dis : Disjoint (M h p b) (M h r b) := Finset.disjoint_left.mpr fun z a c =>
      ne ((Finset.mem_filter.mp (Finset.mem_filter.mp a).1).2.symm.trans
        (Finset.mem_filter.mp (Finset.mem_filter.mp c).1).2)
    rw [←Finset.card_union_of_disjoint dis]
    exact (Finset.card_le_card (Finset.union_subset (subY ..) (subY ..))).trans
      (size.le.trans (min_le_left ..))
  rw [←size,Finset.card_eq_sum_card_fiberwise
    (show Set.MapsTo H (Y:Set ℤ) g.divisors from hi)]
  apply Finset.sum_le_sum
  intro h _
  have maps : Set.MapsTo P ((Y.filter fun z => H z=h):Set ℤ) (g/h).primeFactors := by
    intro z hz
    obtain ⟨a,e⟩ := Finset.mem_filter.mp hz
    rw [←e]
    exact pi z a
  rw [Finset.card_eq_sum_card_fiberwise maps]
  refine le_trans ?_ (Nat.le_add_left _ _)
  apply Finset.sum_le_sum
  intro p _
  simpa [M,Z] using (Finset.card_filter_add_card_filter_not (s:=Z h p) (fun z => x≤z)).symm.le

/-- Exterior sites reached at step h by at least one trace with filled centre. -/
def run (A : Finset (Finset ℤ)) (W : Finset ℤ) (x y : ℤ) (h : ℕ) :=
  W.filter fun z => (z<x ∨ y<z) ∧ (h:ℤ)∣z-x ∧
    ∃ S∈A, Reach x y h S ∧ Reach x z h S

def port (A : Finset (Finset ℤ)) (W : Finset ℤ) (x y : ℤ) (h p : ℕ) :=
  (run A W x y h).filter fun z => ((h*p:ℕ):ℤ)∣z-x

theorem port_sub : port A W x y h p ⊆ run A W x y (h*p) := by
  intro z hz
  obtain ⟨m,d⟩ := Finset.mem_filter.mp hz
  obtain ⟨w,o,_,S,s,c,e⟩ := Finset.mem_filter.mp m
  exact Finset.mem_filter.mpr ⟨w,o,d,S,s,c.mono (dvd_mul_right ..),e.mono (dvd_mul_right ..)⟩

/-- Each occupied p-th position pays for a disjoint block of p consecutive
sites, extending back towards the closer anchor. -/
private theorem blocks {U V : Finset ℤ} {d : ℕ} (pos : 0<d) (xy : x≤y)
    (step : ((d*p:ℕ):ℤ)∣y-x)
    (ends : ∀ z∈U,(z<x ∨ y<z) ∧ ((d*p:ℕ):ℤ)∣z-x)
    (fill : ∀ z∈U,∀ w, (w<x ∨ y<w) → min x z≤w → w≤max x z → (d:ℤ)∣w-x → w∈V) :
    U.card*p ≤ V.card := by
  let R := U ×ˢ Finset.range p
  let f := fun a : ℤ × ℕ => if a.1<x then a.1+(d:ℤ)*a.2 else a.1-(d:ℤ)*a.2
  have dp : (0:ℤ)<d := by exact_mod_cast pos
  have data (a) (ha : a∈R) :
      f a∈V ∧ ((d*p:ℕ):ℤ)∣a.1-x ∧
        ((a.1≤f a ∧ f a<a.1+(d:ℤ)*p ∧ f a<x) ∨
        (f a≤a.1 ∧ a.1<f a+(d:ℤ)*p ∧ y<f a)) := by
    obtain ⟨mem,i⟩ := Finset.mem_product.mp ha
    obtain ⟨side,dv⟩ := ends _ mem
    have dd : (d:ℤ)∣a.1-x := dvd_trans (by rw [Nat.cast_mul]; exact dvd_mul_right ..) dv
    have k := mul_lt_mul_of_pos_left (show (a.2:ℤ)<p by exact_mod_cast Finset.mem_range.mp i) dp
    have ge := mul_nonneg dp.le (Int.natCast_nonneg a.2)
    rcases side with l|r
    · have e := Int.le_of_dvd (show 0<x-a.1 by omega) (show ((d*p:ℕ):ℤ)∣x-a.1 by
        rw [←neg_sub]
        exact dvd_neg.mpr dv)
      rw [Nat.cast_mul] at e
      simp only [f,ite_eq_left l]
      exact ⟨fill _ mem _ (Or.inl (by omega)) (by omega) (by omega) (by
        rw [add_sub_right_comm]; exact dvd_add dd (dvd_mul_right ..)),dv,.inl (by omega)⟩
    have e := Int.le_of_dvd (show 0<a.1-y by omega) (show ((d*p:ℕ):ℤ)∣a.1-y by
      rw [show a.1-y=a.1-x-(y-x) by omega]
      exact dvd_sub dv step)
    rw [Nat.cast_mul] at e
    simp only [f,ite_eq_right (show ¬a.1<x by omega)]
    exact ⟨fill _ mem _ (Or.inr (by omega)) (by omega) (by omega) (by
      rw [sub_right_comm]; exact dvd_sub dd (dvd_mul_right ..)),dv,.inr (by omega)⟩
  have order (a) (ha : a∈R) (b) (hb : b∈R) (eq : f a=f b) : b.1≤a.1 := by
    obtain ⟨_,da,ea⟩ := data _ ha
    obtain ⟨_,db,eb⟩ := data _ hb
    by_contra! lt
    have e := Int.le_of_dvd (sub_pos.mpr lt) (show ((d*p:ℕ):ℤ)∣b.1-a.1 by
      rw [show b.1-a.1=b.1-x-(a.1-x) by omega]
      exact dvd_sub db da)
    rw [Nat.cast_mul] at e
    omega
  have inj : Set.InjOn f R := by
    rintro ⟨u,i⟩ a ⟨v,j⟩ b eq
    have e : u=v := le_antisymm (order _ b _ a eq.symm) (order _ a _ b eq)
    subst v
    simp only [f] at eq
    split at eq <;> simp_all only [add_right_inj,sub_right_inj,
      mul_right_inj' dp.ne',Nat.cast_inj,eq_self]
  have bound := Finset.card_le_card (show R.image f⊆V from
    Finset.image_subset_iff.mpr fun a ha => (data a ha).1)
  rwa [Finset.card_image_of_injOn inj,Finset.card_product,Finset.card_range] at bound

theorem ports (gap : y-x=(g:ℤ)) (gp : 0<g) (div : h*p∣g) (sub : ∀ S∈A,S⊆W) :
    (port A W x y h p).card*p≤(run A W x y h).card := by
  have pos := Nat.pos_of_dvd_of_pos (dvd_trans (dvd_mul_right ..) div) gp
  apply blocks (d:=h) pos (by omega : x≤y) (by rw [gap];exact_mod_cast div)
  · intro z hz
    obtain ⟨m,e⟩ := Finset.mem_filter.mp hz
    exact ⟨(Finset.mem_filter.mp m).2.1,e⟩
  intro z hz w out l u d
  obtain ⟨_,_,_,S,s,mid,hs⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hz).1
  exact Finset.mem_filter.mpr ⟨sub S s (hs w l u d),out,d,S,s,mid,
    fun r a b => hs r (by omega) (by omega)⟩

theorem length (gap : y-x=(g:ℤ)) (gp : 0<g) (xl : 1≤x) (yr : y≤n)
    (small : W⊆Ground n) (div : h∣g) :
    (run A W x y h).card≤(n-1-g)/h := by
  apply (Nat.le_div_iff_mul_le (Nat.pos_of_dvd_of_pos div gp)).mpr
  have inc : Finset.Icc x y⊆Ground n := by
    intro z hz
    have := Finset.mem_Icc.mp hz
    exact (mem_ground _ _).mpr (by omega)
  apply le_trans (blocks (d:=1) (V:=Ground n\Finset.Icc x y) (x:=x) (y:=y)
    (by decide) (by omega) (by rw [gap,one_mul]; exact_mod_cast div) ?_ ?_)
  · rw [Finset.card_sdiff_of_subset inc,ground_card,Int.card_Icc]; omega
  · intro z hz
    obtain ⟨_,o,d,_⟩ := Finset.mem_filter.mp hz
    rw [one_mul]; exact ⟨o,d⟩
  intro z hz w out l u _
  have := (mem_ground n z).mp (small (Finset.mem_filter.mp hz).1)
  exact Finset.mem_sdiff.mpr ⟨(mem_ground _ _).mpr (by omega),
    fun e => by have := Finset.mem_Icc.mp e; omega⟩

def seats (W : Finset ℤ) (x y : ℤ) (g h : ℕ) :=
  (W\{x,y}).filter fun z => Nat.gcd g (z-x).natAbs=h

def inside (g h : ℕ) := if 1<g/h then (g/h).totient else 0

theorem sum_seats (gp : 0<g) (xw : x∈W) (yw : y∈W) (xy : x<y) :
    (∑ h∈g.divisors,(seats W x y g h).card)+2=W.card := by
  have map : Set.MapsTo (fun z : ℤ => Nat.gcd g (z-x).natAbs)
      (↑(W\{x,y}):Set ℤ) g.divisors :=
    fun _ _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,gp.ne'⟩
  unfold seats
  rw [←Finset.card_eq_sum_card_fiberwise map]
  have sub : ({x,y}:Finset ℤ)⊆W := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl <;> assumption
  have cnt : ({x,y}:Finset ℤ).card=2 := by simp [xy.ne]
  rw [←cnt]
  exact Finset.card_sdiff_add_card_eq_card sub

private theorem smaller (gp : 0<g) (div : h∣g) (d : h∣r) (ne : Nat.gcd g r≠h) :
    ∃ p∈(g/h).primeFactors,h*p∣r := by
  have pos := Nat.pos_of_dvd_of_pos div gp
  obtain ⟨a,e⟩ := Nat.dvd_gcd div d
  obtain ⟨p,pprime,pa⟩ := Nat.exists_prime_and_dvd
    (show a≠1 by rintro rfl; simp at e; exact ne e)
  have sub : h*p∣Nat.gcd g r := by rw [e]; exact Nat.mul_dvd_mul_left _ pa
  obtain ⟨b,eq⟩ := sub.trans (Nat.gcd_dvd_left ..)
  have pd : p∣g/h := by rw [eq,Nat.mul_assoc,Nat.mul_div_cancel_left _ pos];exact dvd_mul_right ..
  exact ⟨p,Nat.mem_primeFactors.mpr ⟨pprime,pd,(Nat.div_pos (Nat.le_of_dvd gp div) pos).ne'⟩,
    sub.trans (Nat.gcd_dvd_right ..)⟩

/-- At step h reserve its primitive central sites. A site of the outer
run is either primitive, or passes through at least one prime port. -/
theorem occupied (gap : y-x=(g:ℤ)) (gp : 0<g) (div : h∣g) (mid : Reach x y h W) :
    (run A W x y h).card+inside g h≤(seats W x y g h).card+
      ∑ p∈(g/h).primeFactors,(port A W x y h p).card := by
  let B := run A W x y h
  let C := PrimitiveWindow.sites x g (g/h) (FlankTrace.middle x y W)
  have eq := Nat.div_div_self div gp.ne'
  have inner : inside g h≤C.card := by
    unfold inside
    split
    · rename_i big
      apply FlankTrace.internal gap gp (Nat.div_dvd_of_dvd div) big
      rw [eq]
      intro w l u d
      exact Finset.mem_filter.mpr ⟨mid w l u d,by omega⟩
    exact Nat.zero_le _
  have info {z : ℤ} (m : z∈C) : x≤z ∧ z≤y ∧ z∈seats W x y g h := by
    obtain ⟨i,d⟩ := Finset.mem_filter.mp m
    obtain ⟨j,n⟩ := Finset.mem_sdiff.mp i
    obtain ⟨w,l,u⟩ := Finset.mem_filter.mp j
    refine ⟨l,u,Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨w,n⟩,?_⟩⟩
    rw [show (z-x).natAbs=(z-x).toNat by omega]
    exact d.trans eq
  let P := (g/h).primeFactors.biUnion fun p => port A W x y h p
  have sub : B∪C⊆seats W x y g h∪P := by
    intro z hz
    rcases Finset.mem_union.mp hz with m|m
    swap
    · exact Finset.mem_union_left _ (info m).2.2
    obtain ⟨w,o,d,_⟩ := Finset.mem_filter.mp m
    by_cases e : Nat.gcd g (z-x).natAbs=h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨w,by
        simp only [Finset.mem_insert,Finset.mem_singleton]; omega⟩,e⟩)
    obtain ⟨p,u,l⟩ := smaller gp div (Int.natCast_dvd.mp d) e
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨p,u,Finset.mem_filter.mpr ⟨m,Int.natCast_dvd.mpr l⟩⟩)
  have disj : Disjoint B C := by
    apply Finset.disjoint_left.mpr
    intro z b c
    have := (Finset.mem_filter.mp b).2.1
    have := (info c).1
    have := (info c).2.1
    omega
  have le := (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add_left Finset.card_biUnion_le _))
  rw [Finset.card_union_of_disjoint disj] at le
  exact (Nat.add_le_add_left inner _).trans le

end
end JSP233.GradeFourth
