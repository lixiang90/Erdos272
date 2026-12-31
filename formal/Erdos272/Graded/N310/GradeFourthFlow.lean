module

public import Erdos272.Graded.N310.GradeFourthLinks

@[expose] public section
namespace JSP233.GradeFourth
open StarCompletion APGeometry APCount41 SourceBridge208 EdgeWindow
open ChainTrace (Fault)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {n g t h p q r : ℕ} {x y z : ℤ} {S T W : Finset ℤ} {A : Finset (Finset ℤ)}

variable {M : Labels}

def rate (v : Rates) (h p : ℕ) := unit - residual v h p
def share (v : Rates) (h p : ℕ) := (residual v h p+(p-1))/p

def outgoing (h : ℕ) (v : Rates) := ∑ p∈h.primeFactors,rate v (h/p) p

def surcharge (s q h : ℕ) (v : Rates) :=
  (outgoing h v + (∑ p∈q.primeFactors,share v h p) - unit) * (s/h)

def peak (s q h : ℕ) (v : Rates) :=
  max (if ¬2∣h ∧ 2≤q.primeFactors.card then unit*4 else 0)
    (expense s q h v+surcharge s q h v-unit*(if 1<q then q.totient else 0))

/-- A position at the finer step which is also on the coarse lattice
cancels part of the coarser bill. Charge the remaining fraction by
disjoint blocks of length p. -/
private theorem link (l : Traces n g x y A W M) (div : h∣g)
    (hp : p∈(g/h).primeFactors) (v : Rates) :
    unit * due A M h p + unit * (port A W x y h p).card ≤
      rate v h p*(run A W x y (h*p)).card + residual v h p*due A M h p +
      share v h p*(run A W x y h).card := by
  have pos := (Nat.prime_of_mem_primeFactors hp).pos
  have c : residual v h p≤share v h p*p := by
    have := Nat.mod_add_div (residual v h p+(p-1)) p
    have := Nat.mod_lt (residual v h p+(p-1)) pos
    unfold share
    rw [Nat.mul_comm]
    omega
  have add := Nat.mul_le_mul_left (rate v h p) (l.link div hp)
  have b : residual v h p*(port A W x y h p).card ≤ share v h p*(run A W x y h).card :=
    (Nat.mul_le_mul_right (port A W x y h p).card c).trans (by
    rw [Nat.mul_assoc,Nat.mul_comm p]
    exact Nat.mul_le_mul_left _ (ports l.gap l.gp (multiple div hp) l.sub))
  have eq : unit=rate v h p+residual v h p := by unfold rate residual; omega
  rw [eq,Nat.add_mul,Nat.add_mul]
  rw [Nat.mul_add] at add
  omega

private theorem slope (l : Traces n g x y A W M) (div : h∣g) (v : Rates) :
    outgoing h v*(run A W x y h).card +
        (∑ p∈(g/h).primeFactors,share v h p)*(run A W x y h).card ≤
      unit*(run A W x y h).card + surcharge (n-1-g) (g/h) h v := by
  let c := outgoing h v + (∑ p∈(g/h).primeFactors,share v h p)
  rw [←Nat.add_mul]
  apply (Nat.mul_le_mul_right (run A W x y h).card (show c≤unit+(c-unit) by omega)).trans
  rw [Nat.add_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (length l.gap l.gp l.xl l.yr l.small div)) _

theorem filled (l : Traces n g x y A W M) (div : h∣g) (mid : Reach x y h W) (v : Rates) :
    unit * (∑ p∈(g/h).primeFactors,due A M h p) + outgoing h v*(run A W x y h).card ≤
      unit * (seats W x y g h).card + peak (n-1-g) (g/h) h v +
      ∑ p∈(g/h).primeFactors,rate v h p*(run A W x y (h*p)).card := by
  have pay := Finset.sum_le_sum fun _ hp => link l div hp v
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul] at pay
  have total := l.total div v
  have part := Nat.mul_le_mul_left unit (occupied (A:=A) l.gap l.gp div mid)
  rw [Nat.mul_add,Nat.mul_add] at part
  have add := slope l div v
  have cost : expense (n-1-g) (g/h) h v+surcharge (n-1-g) (g/h) h v-unit*inside g h ≤
      peak (n-1-g) (g/h) h v := le_max_right ..
  omega

theorem node (l : Traces n g x y A W M) (div : h∣g) (v : Rates) :
    unit*(∑ S∈A,cost x y g h S (M S)) + outgoing h v*(run A W x y h).card ≤
      unit * (seats W x y g h).card + peak (n-1-g) (g/h) h v +
      ∑ p∈(g/h).primeFactors,rate v h p*(run A W x y (h*p)).card := by
  let B := A.filter (fun S => Fault x y g S h)
  have eq : (∑ S∈A,cost x y g h S (M S)) =
      B.card*4 + ∑ p∈(g/h).primeFactors,due A M h p := by
    unfold cost due side B
    rw [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,smul_eq_mul,Finset.sum_comm]
    simp only [Finset.sum_add_distrib]
  rw [eq]
  by_cases used : ∃ S∈A,Reach x y h S
  · obtain ⟨S,s,m⟩ := used
    have none : B=∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro T ht
      obtain ⟨u,j⟩ := Finset.mem_filter.mp ht
      have ne : T≠S := by
        rintro rfl
        obtain ⟨i,no,_⟩ := j.2
        exact no (m.mono (dvd_mul_left ..))
      exact ChainTrace.incompatible l.gap l.gp (Finset.mem_inter.mpr ⟨l.left T u,l.left S s⟩)
        (Finset.mem_inter.mpr ⟨l.right T u,l.right S s⟩) j m (l.pair T u S s ne)
    rw [none,Finset.card_empty,Nat.zero_mul,Nat.zero_add]
    exact filled l div (fun w a b c => l.sub S s (m w a b c)) v
  have zero (p : ℕ) (b : Bool) : side A M h p b=0 := by
    apply Finset.sum_eq_zero
    intro S hs
    exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun z hz =>
      used ⟨S,hs,((l.valid S hs).all h p b z hz).mid⟩)
  have empty : run A W x y h=∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨_,_,_,S,s,m,_⟩ := Finset.mem_filter.mp hz
    exact used ⟨S,s,m⟩
  have few : B.card≤1 := by
    apply Finset.card_le_one.mpr
    intro S hs T ht
    obtain ⟨s,a⟩ := Finset.mem_filter.mp hs
    obtain ⟨t,b⟩ := Finset.mem_filter.mp ht
    by_contra ne
    exact ChainTrace.unique_fault l.gap l.gp (Finset.mem_inter.mpr ⟨l.left S s,l.left T t⟩)
      (Finset.mem_inter.mpr ⟨l.right S s,l.right T t⟩) a b (l.pair S s T t ne)
  simp only [empty,Finset.card_empty,mul_zero,due,zero,add_zero,Finset.sum_const_zero]
  apply le_trans _ ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  apply le_trans _ (le_max_left ..)
  rcases B.eq_empty_or_nonempty with e|⟨S,hs⟩
  · simp [e]
  have f := (Finset.mem_filter.mp hs).2
  have p := ChainTrace.composite (q:=g/h) l.gp (Nat.div_dvd_of_dvd div)
    (by rwa [Nat.div_div_self div l.gp.ne'] : Fault x y g S (g/(g/h)))
  rw [ite_eq_left (And.intro f.1 p)]
  exact Nat.mul_le_mul_left unit (by omega)

/-- Reindex the same edge by its coarser end. -/
theorem cancel (gp : 0<g) (v : Rates) (e : ℕ → ℕ) :
    (∑ h∈g.divisors,∑ p∈(g/h).primeFactors,rate v h p*e (h*p)) ≤
      ∑ t∈g.divisors,outgoing t v*e t := by
  let L := g.divisors.sigma (fun h => (g/h).primeFactors)
  let R := g.divisors.sigma Nat.primeFactors
  let f : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun i => ⟨i.1*i.2,i.2⟩
  let w : (Σ _ : ℕ, ℕ) → ℕ := fun i => rate v (i.1/i.2) i.2*e i.1
  have sub : L.image f⊆R := by
    apply Finset.image_subset_iff.mpr
    rintro ⟨h,p⟩ m
    obtain ⟨hg,pq⟩ := Finset.mem_sigma.mp m
    have div := multiple (Nat.dvd_of_mem_divisors hg) pq
    exact Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨div,gp.ne'⟩,Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors pq,dvd_mul_left ..,(Nat.pos_of_dvd_of_pos div gp).ne'⟩⟩
  have inv (i) (hi : i∈L) : (f i).1/(f i).2=i.1 :=
    Nat.mul_div_cancel _ (Nat.prime_of_mem_primeFactors (Finset.mem_sigma.mp hi).2).pos
  have inj : Set.InjOn f L := by
    intro i a j b e
    have id (i) (hi : i∈L) : (⟨(f i).1/(f i).2,(f i).2⟩ : Σ _ : ℕ, ℕ)=i := by
      rw [inv i hi]
    rw [←id _ a,←id _ b,e]
  have le := Finset.sum_le_sum_of_subset sub (f:=w)
  rw [Finset.sum_image inj] at le
  unfold outgoing
  simp only [Finset.sum_mul]
  rw [Finset.sum_sigma' (σ:=fun _ => ℕ),Finset.sum_sigma' (σ:=fun _ => ℕ)]
  apply (Finset.sum_congr rfl ?_).le.trans le
  intro i hi
  unfold w
  rw [inv i hi]

def bill (n g : ℕ) (v : Rates) :=
  (∑ h∈g.divisors,peak (n-1-g) (g/h) h v)/unit

theorem charge (l : Traces n g x y A W M) (xw : x∈W) (yw : y∈W) (v : Rates)
    (ok : ∀ S∈A,min 4 (Defect S)≤∑ h∈g.divisors,cost x y g h S (M S)) :
    (∑ S∈A,min 4 (Defect S))+2 ≤ W.card+bill n g v := by
  have part := Finset.sum_le_sum ok
  rw [Finset.sum_comm] at part
  have cost := Finset.sum_le_sum (s:=g.divisors) fun h hh =>
    node l (Nat.dvd_of_mem_divisors hh) v
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at cost
  have le := cancel l.gp v (fun t => (run A W x y t).card)
  have slots := sum_seats l.gp xw yw (by have := l.gap; have := l.gp; omega)
  unfold bill
  unfold unit at *
  omega

theorem all_traces (gap : y-x=(g:ℤ)) (gp : 0<g) (xl : 1≤x) (yr : y≤n)
    (small : W⊆Ground n) (sub : ∀ S∈A,S⊆W) (left : ∀ S∈A,x∈S) (right : ∀ S∈A,y∈S)
    (pair : ∀ S∈A,∀ T∈A,S≠T → IsAP (S∩T)) (xw : x∈W) (yw : y∈W)
    (v : Rates) (seen : ∀ S∈A,∀ z∈S,∃ d, Contains x y g S d ∧ (d:ℤ)∣z-x ∧ Reach x z d S) :
    (∑ S∈A,min 4 (Defect S))+2≤W.card+bill n g v := by
  choose! M valid ok using (fun S hs => mark gp (left S hs) (seen S hs))
  exact charge (M:=M) ⟨gap,gp,xl,yr,small,sub,left,right,pair,valid⟩ xw yw v ok

end
end JSP233.GradeFourth
