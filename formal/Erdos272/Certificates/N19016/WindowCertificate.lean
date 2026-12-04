module

public import Erdos272.Counting.N19016.AffineWindow

@[expose] public section
namespace JSP233.WindowCertificate
open StarCompletion FirstSparseCut20258 PopulationRanges20258 PopulationBands20258
open NaturalPopulation20258 PopulationTariff20258
set_option autoImplicit false

structure Tariff where
  source : Source
  sound : source.Valid

structure Row where
  upper : ℕ
  percent : ℕ
  tariff : Tariff

def bill (b : ℕ) (q : Source) :=
  PopulationFees20258.bill (n:=b) (PopulationFees20258.tabulate (b-1) 256) q.plan.table+4*b*weights q.extras

def charge (b : ℕ) (q : Source) := bill b q / q.plan.scale + 1

def Row.OK (r : Row) (m a b l : ℕ) : Prop :=
  let q := r.tariff.source
  0<q.plan.scale ∧ (∀ t∈q.plan.table,t.1.Valid m l) ∧
  AffineWindow.Valid (block a b m m l r.percent q.plan.head) l r.upper q.plan.minimum q.plan.head (charge b q)

instance (r : Row) (m a b l : ℕ) : Decidable (r.OK m a b l) := by unfold Row.OK; infer_instance

theorem row_sound {m a b l : ℕ} {r : Row} (room : m+1≤a) (ok : r.OK m a b l) :
    Segment m a b l r.upper := by
  intro N F c T lo hi legal cut many few
  let q := r.tariff.source
  obtain ⟨scale,tests,price⟩ := ok
  have bound : bill b q≤q.plan.scale*charge b q := (Nat.lt_mul_div_succ _ scale).le
  unfold bill at bound
  rw [PopulationFees20258.bill_eq] at bound
  have source : q.Valid := r.tariff.sound
  apply AffineWindow.upper (z:=block a b m m l r.percent q.plan.head) lo hi le_rfl le_rfl
    legal cut price many few
  intro A sub sz
  have low := price.1
  have high := price.2.2.1
  change 161≤a at low
  change b<2^16 at high
  by_cases none : q.extras=[]
  · rw [Source.Valid,ite_eq_left none] at source
    rw [none] at bound
    simp only [weights,List.map_nil,List.sum_nil,Nat.mul_zero,Nat.add_zero] at bound
    exact PopulationPrice20258.family source hi (by omega) (by omega) (by omega) legal sub sz cut.crooked many tests bound
  · rw [Source.Valid,ite_eq_right none] at source
    exact NaturalPopulation20258.family source hi (by omega) (by omega) (by omega) legal sub sz cut.crooked many tests bound

def populationOK (m a b stop : ℕ) : ℕ → List Row → Bool
  | l, [] => decide (l=stop)
  | l, r::rs => decide (r.OK m a b l) && populationOK m a b stop r.upper rs

private theorem population_sound {m a b stop : ℕ} (room : m+1≤a) (rs : List Row) (l : ℕ)
    (ok : populationOK m a b stop l rs=true) : Segment m a b l stop := by
  induction rs generalizing l with
  | nil =>
    have eq : l=stop := of_decide_eq_true ok
    subst l
    intro N F c T _ _ _ _ many few
    exact False.elim ((not_le_of_gt many) few)
  | cons r rs ih =>
    simp only [populationOK,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact join_population (row_sound room ok.1) (ih r.upper ok.2)

theorem strip {m a b : ℕ} (two : 2≤m) (room : m+1≤a) (rs : List Row)
    (ok : populationOK m a b ((m-1)*m+1) 0 rs=true) : Win m a b :=
  complete two (by omega) (population_sound room rs 0 ok)

#print axioms strip
end JSP233.WindowCertificate
