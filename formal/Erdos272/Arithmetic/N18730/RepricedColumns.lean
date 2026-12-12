module

public import Erdos272.Arithmetic.N18818.LayerTariffs

@[expose] public section
namespace JSP233.IntersectionWindow
open PopulationFloors20258 PopulationTariff20258 NaturalPopulation20258 WindowCertificate
open Compressed.Tariffs LocalTariff
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

/-- Remove the outermost intersection of a single size column.
Every larger member has exactly its previous grant. -/
def trim (v : ℕ) (t : Table) : Table := t.map (fun row => match row with
  | (.overlap u a h b,w) => if u=v then (.overlap u a h (b-1),w) else row
  | _ => row)

private theorem unchanged {v s : ℕ} (big : v < s) (t : Table) (e : ℕ) :
    grant (trim v t) s e = grant t s e := by
  induction t with
  | nil => rfl
  | cons r t ih =>
    obtain ⟨r,w⟩ := r
    cases r with
    | marks l k u cl => simpa [trim,grant] using congrArg (w*(Test.marks l k u cl).grant s e + ·) ih
    | overlap u a h b =>
      by_cases eq : u=v
      · subst u
        simpa [trim,grant,Test.grant,Test.applies,not_le_of_gt big] using ih
      · simpa [trim,grant,eq] using congrArg (w*(Test.overlap u a h b).grant s e + ·) ih

/-- One exterior-point charge covers all six reduced cells in these three columns. -/
def table50 : Table := [(.marks 49 14 52 false,1989)] ++
  clip (columns 50 [some (11,39),some (14,38),some (17,37)]) t16.source.plan.table

def plan50 := revise t16.source.plan 6000 table50

def bridge50 : Tariff := ⟨⟨plan50,[]⟩, LocalTariff.valid (p:=t16.source.plan) (z:=53)
  t16.sound (by decide) (by rfl) (window (g:=IndividualFloors20258.prices) (by decide +kernel))⟩

/-- With exterior exceptions the old large-size inequalities still transport verbatim. -/
theorem reviseGood {p : PopulationPrice20258.Plan} {r : Extras} {v head : ℕ}
    (old : Good p r) (lower : head ≤ p.head)
    (small : Window (revise p head (trim v p.table)) r p.minimum v) :
    Good (revise p head (trim v p.table)) r := by
  obtain ⟨four,order,top,stop,scale,sizes,tall,tail,cells⟩ := old
  refine ⟨four,order,top,stop,scale,sizes,lower.trans tall,fun i => lower.trans (tail i),?_⟩
  intro i j
  let s := p.minimum+i.val
  by_cases big : v < s
  · have prev := cells i j
    dsimp only [revise] at prev ⊢
    rw [unchanged big]
    have mono := Nat.mul_le_mul_left p.scale lower
    by_cases one : j.val+1=1
    · rw [ite_eq_left one] at prev ⊢
      exact ⟨mono.trans prev.1,mono.trans prev.2⟩
    · rw [ite_eq_right one] at prev ⊢
      exact mono.trans prev
  · exact small s (Nat.le_add_right ..) (by omega) j

def plan53 := revise t39.source.plan 7988 (trim 52 t39.source.plan.table)

def bridge53 : Tariff := ⟨⟨plan53,t39.source.extras⟩, reviseGood (p:=t39.source.plan) (v:=52)
  (r:=t39.source.extras) t39.sound (by decide)
  (window (g:=IndividualFloors20258.prices) (by decide +kernel))⟩

end JSP233.IntersectionWindow
