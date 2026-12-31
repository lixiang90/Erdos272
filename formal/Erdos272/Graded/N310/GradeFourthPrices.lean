module

public import Erdos272.Graded.N310.GradeFourthFlow

@[expose] public section
namespace JSP233.GradeFourth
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
  if g=6 then [(2,3,4500)] else
  if g=10 then [(5,2,5250)] else
  if g=12 then [(1,2,1200),(1,3,2400),(2,2,4250),(3,2,4500),(6,2,5250)] else
  if g=18 then [(3,2,2400),(3,3,3300),(6,3,4500)] else
  if g=20 then [(2,2,4950),(2,5,4050),(10,2,5250)] else
  if g=24 then [(2,2,3500),(2,3,2250),(3,2,3000),(4,2,4250),(4,3,1125),(6,2,4500),(12,2,5250)] else
  if g=28 then [(2,2,5250),(14,2,5250)] else
  if g=30 then [(1,2,1997),(1,3,2998),(1,5,2004),(2,3,2421),(2,5,3579),(3,2,2379),(3,5,3621),(5,2,671),(5,3,2004),(10,3,750),(15,2,5250)] else
  if g=36 then [(2,2,2400),(2,3,3300),(3,2,1200),(3,3,2400),(4,3,1500),(6,2,4000),(6,3,4500),(12,3,4500),(18,2,5250)] else
  if g=40 then [(2,2,4629),(4,2,5314),(4,5,3686),(20,2,6000)] else
  if g=42 then [(1,7,3000),(2,7,3000),(3,2,4371),(7,2,2400),(7,3,3300),(14,3,4286)] else
  if g=44 then [(22,2,5000)] else
  if g=48 then [(4,2,4333),(6,2,3000),(8,2,5333),(8,3,2000),(12,2,4500),(16,3,4000),(24,2,6000)] else
  if g=50 then [(5,2,5040)] else
  if g=54 then [(9,2,2400),(9,3,3300),(27,2,4800)] else
  if g=56 then [(4,2,5314),(28,2,6000)] else
  if g=60 then [(1,2,400),(2,2,4000),(2,3,4500),(2,5,2192),(3,5,3000),(4,5,6000),(5,3,2250),(6,2,4800),(6,5,1500),(10,2,923),(10,3,2192),(15,2,4500),(20,3,6000),(30,2,6000)] else
  if g=66 then [(33,2,4500)] else
  if g=70 then [(7,2,4800)] else
  if g=72 then [(4,2,4500),(4,3,2250),(6,2,3067),(6,3,3800),(9,2,3000),(12,2,5591),(12,3,4563),(18,2,5943),(36,2,6000)] else
  if g=80 then [(8,2,5250),(20,2,4000)] else
  if g=84 then [(2,3,2420),(2,7,2967),(4,7,3000),(6,2,6000),(7,3,2400),(14,2,4333),(14,3,3000),(21,2,4000),(28,3,6000),(42,2,6000)] else
  if g=90 then [(3,2,2160),(3,3,3120),(3,5,1800),(5,3,1500),(6,3,2723),(6,5,3277),(9,2,3000),(9,5,1200),(10,3,1500),(15,2,2400),(15,3,3300),(30,3,5446),(45,2,3000)] else
  if g=96 then [(8,2,5200),(16,2,6000),(16,3,3600),(48,2,6000)] else
  if g=100 then [(10,2,5891)] else
  if g=108 then [(6,3,3300),(18,2,6000),(27,2,3000)] else
  if g=120 then [(2,5,2988),(4,2,4030),(4,5,5216),(6,2,3364),(6,5,2155),(8,3,2250),(8,5,2400),(10,2,1984),(10,3,2988),(12,2,6000),(15,2,2571),(20,2,6000),(20,3,6000),(24,5,4661),(30,2,6000),(40,3,6000),(60,2,6000)] else
  if g=126 then [(3,3,1980),(3,7,700),(7,3,1500),(9,2,750),(21,2,2400)] else
  if g=140 then [(14,2,4286)] else
  if g=144 then [(8,2,5000),(24,2,6000)] else
  if g=150 then [(5,2,3133),(5,3,2058),(5,5,1857)] else
  if g=168 then [(14,2,4000),(28,2,4000)] else
  if g=180 then [(3,2,400),(6,2,2950),(6,3,3712),(6,5,2500),(10,2,5143),(18,2,2662),(30,2,3000)] else
  if g=210 then [(7,2,2727)] else
  []

def rates (g h p : ℕ) :=
  match (weights g).find? (fun z => z.1==h && z.2.1==p) with
  | some a => a.2.2
  | none => 0

def spikes : List (ℕ × ℕ) := [(30,3),(60,10),(210,8),(270,8),(315,8)]

def test (g : ℕ) := decide (bill 317 g (rates g) ≤ 20+SpikeWeight.extra g spikes)

private theorem pass {i j : ℕ} (le : i≤g) (hi : g < i+j)
    (ok : (List.range' i j).all test=true) :
    bill 317 g (rates g) ≤ 20+SpikeWeight.extra g spikes :=
  of_decide_eq_true (List.all_eq_true.mp ok _ (List.mem_range'_1.mpr ⟨le,hi⟩))

theorem uniform (gp : 0<g) (hg : g≤316) :
    bill 317 g (rates g) ≤ 20+SpikeWeight.extra g spikes := by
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
  exact pass (i:=313) (j:=4) (by omega) (by omega) (by decide +kernel)

end
end JSP233.GradeFourth
