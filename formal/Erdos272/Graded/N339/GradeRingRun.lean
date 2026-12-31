module

public import Erdos272.Graded.N339.GradeRingCycle

@[expose] public section
namespace JSP233.GradeRing
open GradeBelow StarCompletion PrivatePairExistence GradeCycle
open GradeRange (chunk)
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

local macro "check_cost" : tactic => `(tactic| (
  iterate 4 (apply chunk 6; · as_aux_lemma => decide +kernel)
  as_aux_lemma => decide +kernel))

/-- The same length increases work for every ground size in this band. -/
theorem common {N : ℕ} {F : Finset (Finset ℤ)} {d : ℤ}
    (lo : 339≤N) (hi : N≤364) (hd : d∈Ground N) (law : Legal (Ground N) F)
    (bad : B N<F.card) (root : Shared F d (topSize N)) : False := by
  obtain ⟨H,c,L,R,P,T,_,card,g⟩ := prepare lo (by omega) hd law bad root
  have over : B N<H.card := by omega
  have h85 : Beyond N c 85 H := by
    intro S hs out
    have low := minimum (by omega) (by omega) g.start.legal over g.common S
      (Finset.mem_filter.mpr ⟨hs,out⟩)
    unfold lower at low
    split_ifs at low <;> omega
  have h93 := GradeRing.advance (m:=4) (o:=93) (j:=75) (e:=13969) lo hi g over h85
    [(512,1530,0,7500,0),(616,1030,0,5000,0),(649,890,0,3400,0),(663,850,0,0,0),
     (679,810,0,0,0),(695,770,0,0,0),(712,730,0,0,0),(733,670,0,0,1670),
     (761,630,0,0,1630),(792,570,0,0,1570),(832,490,0,0,1490),(870,410,0,0,1410),
     (913,350,0,0,1350),(953,290,0,16,1290),(1000,204,1204,0,0)]
    (by decide) (by check_cost) (by as_aux_lemma => decide +kernel)
  have h99 := GradeRing.advance (m:=4) (o:=99) (j:=50) (e:=13526) lo hi g over h93
    [(522,1530,0,7500,0),(621,1010,0,4100,0),(654,870,0,4100,0),(665,830,0,1500,0),
     (675,810,0,0,0),(684,770,0,0,1770),(701,750,0,0,1750),(722,710,0,0,1710),
     (751,650,0,0,1650),(782,590,0,0,1590),(823,510,0,0,1510),(868,430,0,0,1430),
     (909,350,0,0,1350),(948,290,0,0,1290),(1000,204,1204,0,1204)]
    (by decide) (by check_cost) (by as_aux_lemma => decide +kernel)
  have h108 := GradeRing.advance (m:=4) (o:=108) (j:=50) (e:=12836) lo hi g over h99
    [(541,1530,0,7500,0),(635,970,0,4100,0),(662,850,0,3400,0),(672,810,0,2800,0),
     (681,790,0,0,1790),(691,770,0,0,1770),(704,730,0,0,1730),(720,710,0,0,1710),
     (741,650,0,0,1650),(771,610,0,0,1610),(804,530,0,0,1530),(846,470,0,0,1470),
     (892,390,0,0,1390),(930,330,0,60,1330),(983,216,1216,0,1216),(1000,204,1204,0,0)]
    (by decide) (by check_cost) (by as_aux_lemma => decide +kernel)
  have h125 := GradeRing.advance (m:=4) (o:=125) (j:=76) (e:=11419) lo hi g over h108
    [(565,1450,0,7500,0),(661,870,0,4100,0),(689,770,0,3400,0),(701,730,0,1200,1730),
     (717,710,0,610,1710),(737,670,0,0,1670),(758,630,0,0,1630),(790,570,0,0,1570),
     (823,490,0,0,1490),(866,430,0,0,1430),(907,350,0,0,1350),(951,290,0,0,1290),
     (1000,204,1204,0,0)]
    (by decide) (by check_cost) (by as_aux_lemma => decide +kernel)
  have h150 := GradeRing.advance (m:=4) (o:=150) (j:=74) (e:=9878) lo hi g over h125
    [(572,1410,0,7500,0),(676,850,0,4100,0),(705,730,0,3400,0),(718,690,0,1200,1690),
     (735,670,0,970,1670),(753,630,0,610,1630),(775,590,0,0,1590),(798,530,0,0,1530),
     (832,490,0,0,1490),(868,430,0,16,1430),(909,350,0,0,1350),(953,290,0,10,1290),
     (1000,204,1204,0,0)]
    (by decide) (by check_cost) (by as_aux_lemma => decide +kernel)
  have h190 := GradeRing.advance (m:=3) (o:=190) (j:=70) (e:=10207) lo hi g over h150
    [(604,1270,0,6200,0),(700,770,0,3400,0),(721,710,0,970,1710),(748,650,0,970,1650),
     (776,590,0,490,1590),(810,530,0,0,1530),(845,470,0,0,1470),(893,390,0,26,1390),
     (944,310,0,90,1310),(1000,204,1204,0,1204)]
    (by decide) (by check_cost) (by as_aux_lemma => decide +kernel)
  have h250 := GradeRing.advance (m:=3) (o:=250) (j:=62) (e:=6940) lo hi g over h190
    [(619,1210,0,6200,0),(719,730,0,3400,0),(741,650,0,2800,0),(766,610,0,970,1610),
     (797,550,0,770,1550),(829,490,0,610,1490),(865,430,0,40,1430),(904,370,0,130,1370),
     (955,290,0,60,1290),(1000,204,1204,0,0)]
    (by decide) (by check_cost) (by as_aux_lemma => decide +kernel)
  have h318 := GradeRing.advance (m:=2) (o:=318) (j:=52) (e:=6118) lo hi g over h250
    [(671,950,0,4100,0),(731,690,0,2800,0),(757,610,0,2300,0),(786,570,0,610,1570),
     (817,510,0,490,1510),(849,450,0,310,1450),(884,390,0,240,1390),(910,350,0,40,1350),
     (936,310,0,40,1310),(1000,204,1204,0,1204)]
    (by decide) (by check_cost) (by as_aux_lemma => decide +kernel)
  have h385 := GradeRing.advance (m:=2) (o:=385) (j:=50) (e:=3569) lo hi g over h318
    [(664,970,0,4100,0),(727,690,0,2800,0),(756,630,0,610,1630),(786,570,0,610,1570),
     (817,510,0,490,1510),(850,450,0,390,1450),(885,390,0,310,1390),(922,330,0,180,1330),
     (1000,204,1204,90,1204)]
    (by decide) (by check_cost) (by as_aux_lemma => decide +kernel)
  have h427 := GradeRing.advance (m:=2) (o:=427) (j:=50) (e:=2807) lo hi g over h385
    [(626,1030,0,4100,0),(681,790,0,2800,0),(712,730,0,610,1730),(739,670,0,610,1670),
     (776,590,0,490,1590),(816,510,0,390,1510),(849,450,0,310,1450),(884,390,0,310,1390),
     (920,330,0,180,1330),(1000,204,1204,60,1204)]
    (by decide) (by check_cost) (by as_aux_lemma => decide +kernel)
  have h477 := GradeRing.advance (m:=1) (o:=477) (j:=50) (e:=3722) lo hi g over h427
    [(714,710,0,1900,0),(769,610,0,26,1610),(818,510,0,40,1510),(860,430,0,10,1430),
     (894,370,0,10,1370),(917,330,0,0,1330),(1000,215,1215,16,1215)]
    (by decide) (by check_cost) (by as_aux_lemma => decide +kernel)
  have h526 := GradeRing.advance (m:=1) (o:=526) (j:=50) (e:=2358) lo hi g over h477
    [(657,870,0,2300,0),(688,790,0,130,1790),(730,690,0,40,1690),(776,590,0,26,1590),
     (826,490,0,10,1490),(869,410,0,0,1410),(892,370,0,0,1370),(916,330,0,5,1330),
     (1000,210,1210,26,1210)]
    (by decide) (by check_cost) (by as_aux_lemma => decide +kernel)
  have h570 := GradeRing.advance (m:=1) (o:=570) (j:=50) (e:=1181) lo hi g over h526
    [(630,930,0,2300,0),(664,850,0,60,1850),(704,750,0,16,1750),(757,630,0,16,1630),
     (806,530,0,26,1530),(858,430,0,0,1430),(892,370,0,0,1370),(998,216,1216,26,1216),
     (1000,204,1204,130,0)]
    (by decide) (by check_cost) (by as_aux_lemma => decide +kernel)
  have h580 := GradeRing.advance (m:=1) (o:=580) (j:=50) (e:=1181) lo hi g over h570
    [(607,990,0,2300,0),(719,750,0,26,1750),(823,510,0,10,1510),(895,370,0,0,1370),
     (1000,215,1215,60,1215)]
    (by decide) (by check_cost) (by as_aux_lemma => decide +kernel)
  obtain ⟨S,hS,short⟩ := GradeDense.short58 (by omega) (by omega) g.start.root_mem g.start.legal over
  obtain ⟨hs,out⟩ := Finset.mem_filter.mp hS
  have := h580 S hs out
  omega

end JSP233.GradeRing
