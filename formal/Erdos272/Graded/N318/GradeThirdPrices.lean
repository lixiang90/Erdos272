module

public import Erdos272.Graded.N318.GradeThirdFlow

@[expose] public section
namespace JSP233.GradeThird
open StarCompletion APGeometry APCount41 SourceBridge208 EdgeWindow
open ChainTrace (Fault)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {n g t h p q r : ℕ} {x y z : ℤ} {S T W : Finset ℤ} {A : Finset (Finset ℤ)}

/-- Integer transfer rates in units of 1/6000. Unlisted edges use zero.
The proof only uses the verified sum in uniform. -/
def weights (g : ℕ) : List (ℕ × ℕ × ℕ) :=
  if g=6 then [(1,2,2471)] else
  if g=12 then [(1,2,1059),(1,3,2294),(2,3,1500),(3,2,4000),(6,2,5000)] else
  if g=18 then [(3,2,2471),(6,3,4000)] else
  if g=20 then [(2,2,5000),(10,2,5000)] else
  if g=24 then [(2,2,3667),(2,3,3556),(4,2,4333),(4,3,1500),(6,2,4000),(12,2,5000)] else
  if g=28 then [(14,2,5000)] else
  if g=30 then [(1,5,3271),(2,3,2029),(2,5,1971),(3,2,2771),(3,5,2229),(5,2,2362),(5,3,3271),(10,3,1000),(15,2,5000)] else
  if g=36 then [(2,2,1765),(2,3,2824),(3,2,1059),(3,3,2294),(6,2,4333),(6,3,4750),(18,2,5000)] else
  if g=40 then [(4,2,5200),(4,5,2800),(10,2,2700),(20,2,5000)] else
  if g=42 then [(3,2,2353),(7,2,2471),(7,3,3353),(14,3,4000),(21,2,2000)] else
  if g=48 then [(4,2,4500),(8,2,5333),(8,3,2500),(12,2,4000),(16,3,4000),(24,2,6000)] else
  if g=50 then [(5,2,5000)] else
  if g=54 then [(9,3,3353),(27,2,4800)] else
  if g=56 then [(28,2,4800)] else
  if g=60 then [(1,2,342),(2,2,3600),(2,3,4283),(2,5,1354),(3,5,1000),(4,5,4000),(5,2,896),(5,3,2587),(6,2,4800),(6,5,417),(10,2,1000),(10,3,2250),(15,2,4000),(20,3,3000),(30,2,6000)] else
  if g=66 then [(11,3,3353),(33,2,3000)] else
  if g=70 then [(7,5,5000),(35,2,4000)] else
  if g=72 then [(6,2,4000),(6,3,3000),(12,2,6000),(12,3,4000),(18,2,4000),(24,3,4200),(36,2,6000)] else
  if g=78 then [(39,2,4000)] else
  if g=80 then [(8,2,5175),(40,2,5825)] else
  if g=84 then [(2,7,3275),(6,2,6000),(7,3,2294),(14,2,4667),(14,3,3000),(21,2,4000),(42,2,6000)] else
  if g=90 then [(3,3,2107),(3,5,2353),(5,3,1000),(6,3,2471),(6,5,1529),(9,2,3044),(9,5,1147),(15,2,2471),(15,3,3353),(45,2,3000)] else
  if g=96 then [(8,2,4800),(16,2,6000),(16,3,3600),(48,2,6000)] else
  if g=100 then [(10,2,5000)] else
  if g=108 then [(6,3,2824),(18,2,4909),(18,3,4500),(27,2,3000),(54,2,6000)] else
  if g=120 then [(4,2,3613),(4,3,2965),(4,5,2626),(6,2,2168),(6,5,1832),(8,3,1000),(8,5,2400),(10,2,3176),(10,3,3882),(12,2,6000),(15,2,2000),(20,2,6000),(20,3,3793),(30,2,6000),(40,3,6000),(60,2,6000)] else
  if g=126 then [(3,3,1000),(7,3,1000),(21,2,3600)] else
  if g=132 then [(22,2,6000)] else
  if g=144 then [(8,2,5000),(24,2,5533)] else
  if g=150 then [(5,2,2550),(5,3,2300),(5,5,1000),(10,3,1000),(15,2,1000)] else
  if g=168 then [(14,2,4000),(14,3,3000),(28,2,4000),(28,3,3000)] else
  if g=180 then [(6,2,2800),(6,3,3050),(6,5,2500),(10,2,4737),(15,3,2000),(18,2,2000),(30,2,3000)] else
  if g=210 then [(7,3,1765)] else
  []

def rates (g h p : ℕ) :=
  match (weights g).find? (fun z => z.1==h && z.2.1==p) with
  | some a => a.2.2
  | none => 0

def spikes : List (ℕ × ℕ) := [(60,3),(210,6),(270,6),(315,6),(330,6)]

def test (g : ℕ) := decide (bill 338 g (rates g) ≤ 15+SpikeWeight.extra g spikes)

private theorem pass {i j : ℕ} (le : i≤g) (hi : g < i+j)
    (ok : (List.range' i j).all test=true) :
    bill 338 g (rates g) ≤ 15+SpikeWeight.extra g spikes :=
  of_decide_eq_true (List.all_eq_true.mp ok _ (List.mem_range'_1.mpr ⟨le,hi⟩))

theorem uniform (gp : 0<g) (hg : g≤337) :
    bill 338 g (rates g) ≤ 15+SpikeWeight.extra g spikes := by
  by_cases h0 : g<25
  · exact pass (i:=1) (j:=24) (by omega) (by omega) (by decide +kernel)
  by_cases h1 : g<49
  · exact pass (i:=25) (j:=24) (by omega) (by omega) (by decide +kernel)
  by_cases h2 : g<73
  · exact pass (i:=49) (j:=24) (by omega) (by omega) (by decide +kernel)
  by_cases h3 : g<97
  · exact pass (i:=73) (j:=24) (by omega) (by omega) (by decide +kernel)
  by_cases h4 : g<121
  · exact pass (i:=97) (j:=24) (by omega) (by omega) (by decide +kernel)
  by_cases h5 : g<145
  · exact pass (i:=121) (j:=24) (by omega) (by omega) (by decide +kernel)
  by_cases h6 : g<169
  · exact pass (i:=145) (j:=24) (by omega) (by omega) (by decide +kernel)
  by_cases h7 : g<193
  · exact pass (i:=169) (j:=24) (by omega) (by omega) (by decide +kernel)
  by_cases h8 : g<217
  · exact pass (i:=193) (j:=24) (by omega) (by omega) (by decide +kernel)
  by_cases h9 : g<241
  · exact pass (i:=217) (j:=24) (by omega) (by omega) (by decide +kernel)
  by_cases h10 : g<265
  · exact pass (i:=241) (j:=24) (by omega) (by omega) (by decide +kernel)
  by_cases h11 : g<289
  · exact pass (i:=265) (j:=24) (by omega) (by omega) (by decide +kernel)
  by_cases h12 : g<313
  · exact pass (i:=289) (j:=24) (by omega) (by omega) (by decide +kernel)
  by_cases h13 : g<337
  · exact pass (i:=313) (j:=24) (by omega) (by omega) (by decide +kernel)
  exact pass (i:=337) (j:=1) (by omega) (by omega) (by decide +kernel)

end
end JSP233.GradeThird
