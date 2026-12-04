module

public import Erdos272.Counting.N18979.RootedLayer
public import Erdos272.Certificates.N19016.WindowCertificate

@[expose] public section
namespace JSP233.ClusterWindow
open StarCompletion PrivatePairExistence PaddedSource20258 IntrinsicTriples208 FirstSparseCut20258
open PopulationRanges20258 PopulationBands20258 NaturalPopulation20258 PopulationTariff20258
open WindowCertificate (Tariff bill charge)
open scoped Classical BigOperators
set_option autoImplicit false

/-- The same verified tariff applies to the long part of any subfamily. -/
private theorem pay {N b L m : ℕ} {F A : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    (p : Tariff) (hi : N≤b) (cap : N≤2^18) (two : 2≤N) (room : m+1≤N)
    (legal : Legal (Ground N) F) (cut : Cut N F m c T) (many : L*(N-2)<(CrookedMembers F).card)
    (sub : A⊆CrookedMembers F) (sz : ∀ S∈A,p.source.plan.minimum≤S.card)
    (scale : 0<p.source.plan.scale) (tests : ∀ t∈p.source.plan.table,t.1.Valid m L) :
    p.source.plan.head*A.card≤(∑ S∈A,(Pool S).card)+charge b p.source := by
  let q := p.source
  have bound : bill b q≤q.plan.scale*charge b q := (Nat.lt_mul_div_succ _ scale).le
  unfold WindowCertificate.bill at bound
  rw [PopulationFees20258.bill_eq] at bound
  have source : q.Valid := p.sound
  by_cases none : q.extras=[]
  · rw [Source.Valid,ite_eq_left none] at source
    rw [none] at bound
    simp only [weights,List.map_nil,List.sum_nil,Nat.mul_zero,Nat.add_zero] at bound
    exact PopulationPrice20258.family source hi cap two room legal sub sz cut.crooked many tests bound
  · rw [Source.Valid,ite_eq_right none] at source
    exact NaturalPopulation20258.family source hi cap two room legal sub sz cut.crooked many tests bound

structure Row where
  upper : ℕ
  price : ℕ
  tariff : Tariff
  packed : Bool := false

def Row.OK (r : Row) (m a b L : ℕ) : Prop :=
  let q := r.tariff.source
  let z := block a b m m L 0 r.price
  let d := z.length+1
  let h := q.plan.head
  0<q.plan.scale ∧ (∀ t∈q.plan.table,t.1.Valid m L) ∧
  if r.packed then RootedLayer.Gate m q.plan.minimum L ∧
    AffineWindow.Valid z L r.upper d h (charge b q+(h-UniformNumeric84364.value d)*
      (RootedLayer.copies m q.plan.minimum*(2*b)))
  else AffineWindow.Valid z L r.upper q.plan.minimum h (charge b q)

instance (r : Row) (m a b L : ℕ) : Decidable (r.OK m a b L) := by unfold Row.OK; infer_instance

private theorem row_sound {m a b L : ℕ} {r : Row} (space : m+1≤a) (ok : r.OK m a b L) :
    Segment m a b L r.upper := by
  classical
  intro N F c T lo hi legal cut many few
  let q := r.tariff.source
  let z := block a b m m L 0 r.price
  obtain ⟨scale,tests,choice⟩ := ok
  by_cases usePack : r.packed=true
  · rw [ite_eq_left usePack] at choice
    obtain ⟨gate,price⟩ := choice
    have low : 161≤a := price.1
    have high : b<2^16 := price.2.2.1
    apply AffineWindow.upper (z:=z) lo hi le_rfl le_rfl legal cut price many few
    intro A sub sz
    let s := q.plan.minimum
    let h := q.plan.head
    let d := z.length+1
    let w := min h (UniformNumeric84364.value d)
    let long := A.filter (fun S => s≤S.card)
    let short := A.filter (fun S => ¬s≤S.card)
    have sl : short⊆CrookedMembers F := (Finset.filter_subset _ _).trans sub
    have mpos : 2≤m := price.2.2.2.1
    have fewShort := RootedLayer.count (by omega) (by omega) (by omega) legal cut many gate sl
      (fun S hs => Nat.lt_of_not_ge (Finset.mem_filter.mp hs).2)
    have longPay := pay r.tariff hi (by omega) (by omega) (by omega) legal cut many
      ((Finset.filter_subset _ _ : long⊆A).trans sub) (fun _ hs => (Finset.mem_filter.mp hs).2) scale tests
    have floor (S : Finset ℤ) (hs : S∈short) : w≤(Pool S).card :=
      UniformCardPool20258.pool_floor (by omega : N≤2^18) (legal.1 S (Finset.mem_filter.mp (sl hs)).1)
        (Finset.mem_filter.mp (sl hs)).2 price.2.2.2.2.2.2.1 price.2.2.2.2.2.2.2.1
        (sz S (Finset.mem_filter.mp hs).1) (min_le_right ..)
    have shortPay : w*short.card≤∑ S∈short,(Pool S).card := by
      simpa only [Finset.sum_const,smul_eq_mul,Nat.mul_comm w] using Finset.sum_le_sum floor
    have parts : long.card+short.card=A.card := Finset.card_filter_add_card_filter_not (s:=A) _
    have mass : (∑ S∈long,(Pool S).card)+(∑ S∈short,(Pool S).card)=∑ S∈A,(Pool S).card :=
      Finset.sum_filter_add_sum_filter_not A _ _
    let extra := h-UniformNumeric84364.value d
    have split : w+extra=h := by dsimp only [w,extra]; omega
    have chargeShort := Nat.mul_le_mul_left extra (fewShort.trans
      (Nat.mul_le_mul_left (RootedLayer.copies m s) (Nat.mul_le_mul_left 2 hi)))
    change h*A.card≤_+(charge b q+extra*(RootedLayer.copies m s*(2*b)))
    change h*long.card≤(∑ S∈long,(Pool S).card)+charge b q at longPay
    have shortPrice : h*short.card=w*short.card+extra*short.card := by rw [←Nat.add_mul,split]
    rw [←parts,Nat.mul_add,shortPrice,←mass]
    omega
  · rw [ite_eq_right usePack] at choice
    have low : 161≤a := choice.1
    have high : b<2^16 := choice.2.2.1
    apply AffineWindow.upper (z:=z) lo hi le_rfl le_rfl legal cut choice many few
    intro A sub sz
    exact pay r.tariff hi (by omega) (by omega) (by omega) legal cut many sub sz scale tests

def covered (m a b stop : ℕ) : ℕ → List Row → Bool
  | l, [] => decide (l=stop)
  | l, r::rs => decide (r.OK m a b l) && covered m a b stop r.upper rs

/-- A checked chain pays for every population between its specified endpoints. -/
theorem covered_segment {m a b stop : ℕ} (space : m+1≤a) (rs : List Row) (l : ℕ)
    (ok : covered m a b stop l rs=true) : Segment m a b l stop := by
  induction rs generalizing l with
  | nil =>
    have eq : l=stop := of_decide_eq_true ok
    subst l
    intro N F c T _ _ _ _ many few
    exact False.elim ((not_le_of_gt many) few)
  | cons r rs ih =>
    simp only [covered,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact join_population (row_sound space ok.1) (ih _ ok.2)

theorem strip {m a b : ℕ} (two : 2≤m) (space : m+1≤a) (rs : List Row)
    (ok : covered m a b ((m-1)*m+1) 0 rs=true) : Win m a b :=
  complete two (by omega) (covered_segment space rs 0 ok)

end JSP233.ClusterWindow
