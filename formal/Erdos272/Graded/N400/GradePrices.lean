module

public import Erdos272.Graded.N400.GradeFlow

@[expose] public section
namespace JSP233.GradeFlow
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
  if g=12 then [(2,3,4650),(6,2,5400)] else
  if g=18 then [(6,3,4800)] else
  if g=20 then [(5,2,4800),(10,2,5400)] else
  if g=24 then [(2,3,1800),(3,2,3600),(6,2,4800),(12,2,5400)] else
  if g=28 then [(14,2,5400)] else
  if g=30 then [(1,2,4100),(1,3,3660),(1,5,1300),(2,3,3000),(2,5,4200),(3,2,1800),(3,5,4800),(5,3,900),(15,2,5400)] else
  if g=36 then [(2,2,4800),(3,3,3900),(4,3,2400),(6,2,3200),(6,3,3900),(9,2,1800),(12,3,4800),(18,2,5400)] else
  if g=40 then [(4,2,5520),(8,5,3600),(10,2,4800),(20,2,6000)] else
  if g=42 then [(1,7,3261),(2,3,2525),(3,2,2961),(6,7,2400),(7,2,2348),(7,3,3261),(21,2,5400)] else
  if g=48 then [(2,3,3600),(6,2,3600),(8,2,5500),(12,2,4800),(16,3,4500),(24,2,6000)] else
  if g=54 then [(3,2,4800),(6,3,2400)] else
  if g=56 then [(4,2,5266),(28,2,6000)] else
  if g=60 then [(1,3,300),(1,5,1500),(2,2,4000),(2,3,4100),(2,5,1661),(3,5,3900),(4,5,6000),(5,3,1500),(6,2,5200),(10,2,215),(10,3,1661),(12,5,2000),(15,2,4800),(20,3,5393),(30,2,6000)] else
  if g=66 then [(33,2,5000)] else
  if g=70 then [(5,2,5143)] else
  if g=72 then [(3,3,4200),(4,2,4800),(6,3,2040),(8,3,2400),(9,2,3360),(12,2,2800),(12,3,3600),(18,2,4800),(24,3,3600),(36,2,6000)] else
  if g=80 then [(4,2,5467),(8,2,6000),(20,2,4667),(40,2,6000)] else
  if g=84 then [(2,2,3829),(2,3,4372),(2,7,1297),(4,7,4800),(6,2,5518),(7,3,4426),(14,3,2212),(21,2,4667),(28,3,4169),(42,2,6000)] else
  if g=90 then [(1,5,334),(3,2,4670),(3,3,3544),(3,5,1188),(5,2,4500),(6,3,3225),(6,5,3975),(9,2,1575),(9,5,4781),(10,3,2400),(15,2,625),(15,3,1969),(30,3,6000),(45,2,6000)] else
  if g=96 then [(8,2,5429),(16,2,6000),(16,3,4286),(48,2,6000)] else
  if g=100 then [(10,2,6000)] else
  if g=108 then [(6,3,3652),(9,3,4888),(18,2,4800),(27,2,3776),(36,3,6000)] else
  if g=112 then [(8,2,5143)] else
  if g=120 then [(1,2,400),(2,2,3828),(2,3,1770),(2,5,1500),(4,2,4443),(4,3,1821),(4,5,6000),(5,3,4200),(6,2,3218),(6,5,1991),(8,3,1716),(8,5,5355),(10,3,1500),(12,2,5998),(12,5,1203),(15,2,3600),(20,2,5284),(20,3,5982),(24,5,6000),(30,2,6000),(40,3,6000),(60,2,6000)] else
  if g=126 then [(3,2,4343),(6,3,3600),(7,3,3283),(9,7,2900),(21,2,3500),(63,2,3000)] else
  if g=132 then [(22,2,6000),(22,3,3600)] else
  if g=140 then [(10,2,4200),(14,2,6000)] else
  if g=144 then [(6,3,3467),(8,2,4000),(12,2,3334),(12,3,4000),(18,2,3334),(24,2,6000),(36,2,6000)] else
  if g=150 then [(5,2,4400),(5,3,3300),(10,3,3600),(15,5,4500),(25,2,3000),(75,2,3000)] else
  if g=168 then [(4,3,3359),(12,2,6000),(14,2,3913),(14,3,4435),(21,2,2572),(28,2,6000),(42,2,6000),(84,2,6000)] else
  if g=180 then [(2,3,3600),(3,3,2537),(6,2,3800),(6,3,4350),(6,5,3478),(9,5,1625),(10,2,4955),(10,3,2551),(12,3,3000),(15,3,2478),(18,2,6000),(30,2,6000),(36,5,6000),(45,2,2103)] else
  if g=210 then [(1,2,1943),(3,2,600),(5,2,3143),(5,3,2143),(7,2,3133),(7,3,5267),(14,3,1000),(21,2,2966)] else
  if g=240 then [(4,3,2567),(8,2,2800),(8,5,6000),(10,3,3000),(20,2,2400),(20,3,4000),(40,2,6000),(40,3,6000)] else
  if g=252 then [(14,2,4354)] else
  if g=270 then [(9,2,3140)] else
  []

def rates (g h p : ℕ) :=
  match (weights g).find? (fun z => z.1==h && z.2.1==p) with
  | some a => a.2.2
  | none => 0

def spikes : List (ℕ × ℕ) := [(60,12),(120,3),(450,5)]

def test (g : ℕ) := decide (bill 469 g (rates g) ≤ 35+SpikeWeight.extra g spikes)

private theorem pass {i j : ℕ} (le : i≤g) (hi : g < i+j)
    (ok : (List.range' i j).all test=true) :
    bill 469 g (rates g) ≤ 35+SpikeWeight.extra g spikes :=
  of_decide_eq_true (List.all_eq_true.mp ok _ (List.mem_range'_1.mpr ⟨le,hi⟩))

theorem uniform (gp : 0<g) (hg : g≤468) :
    bill 469 g (rates g) ≤ 35+SpikeWeight.extra g spikes := by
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
  by_cases h14 : g<361
  · exact pass (i:=337) (j:=24) (by omega) (by omega) (by decide +kernel)
  by_cases h15 : g<385
  · exact pass (i:=361) (j:=24) (by omega) (by omega) (by decide +kernel)
  by_cases h16 : g<409
  · exact pass (i:=385) (j:=24) (by omega) (by omega) (by decide +kernel)
  by_cases h17 : g<433
  · exact pass (i:=409) (j:=24) (by omega) (by omega) (by decide +kernel)
  by_cases h18 : g<457
  · exact pass (i:=433) (j:=24) (by omega) (by omega) (by decide +kernel)
  exact pass (i:=457) (j:=12) (by omega) (by omega) (by decide +kernel)

end
end JSP233.GradeFlow
