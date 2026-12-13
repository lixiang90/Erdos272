module

public import Erdos272.Certificates.N1420.FusionBands
public import Erdos272.Certificates.N1500.MinimumBands

@[expose] public section
namespace JSP233.FusionWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows11 : List Row :=
  [mark 15 1 40,mark 16 1 8,mark 17 1 18,mark 18 1 3,
   mark 19 1 19,mark 20 1 6,mark 21 1 11,mark 22 1 9,
   mark 23 1 25,mark 24 1 4,mark 25 1 20,mark 26 1 11,
   mark 27 1 19,mark 28 1 10,mark 29 1 33,mark 31 1 30,
   mark 32 1 16,mark 33 1 19,mark 34 1 15,mark 35 1 28,
   mark 36 1 6,mark 37 1 36,mark 38 1 17,mark 39 1 26,
   mark 40 1 12,mark 41 1 48,mark 42 1 1,mark 43 1 43,
   mark 44 1 18,mark 45 1 21,mark 46 1 21,mark 47 1 53,
   mark 48 1 8,mark 49 1 46,mark 50 1 15,mark 51 1 29,
   pin 225 2 752]
theorem band11 : FiniteCuts19227.Band 11 12 1420 1459 :=
  SpikeWindow.bands (h:=1522) rows11 [8,9,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51]
    0 750 [1441,1459]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

private def rows13 : List Row :=
  [mark 15 1 26,mark 16 1 8,mark 17 1 18,mark 18 1 3,
   mark 19 1 19,mark 20 1 6,mark 21 1 11,mark 22 1 9,
   mark 23 1 25,mark 24 1 4,mark 25 1 20,mark 26 1 11,
   mark 27 1 19,mark 28 1 10,mark 29 1 33,mark 31 1 30,
   mark 32 1 16,mark 33 1 19,mark 34 1 15,mark 35 1 28,
   mark 36 1 6,mark 37 1 36,mark 38 1 17,mark 39 1 26,
   mark 40 1 12,mark 41 1 48,mark 42 1 1,mark 43 1 43,
   mark 44 1 18,mark 45 1 21,mark 46 1 21,mark 47 1 53,
   mark 48 1 8,mark 49 1 46,mark 50 1 15,mark 51 1 32,
   mark 52 1 17,pin 225 2 731]
theorem band13 : FiniteCuts19227.Band 13 13 1420 1459 :=
  SpikeWindow.bands (h:=1522) rows13 [9,10,11,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52]
    27 734 [1459]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

private def rows14 : List Row :=
  [mark 15 1 24,mark 16 1 8,mark 17 1 18,mark 18 1 3,
   mark 19 1 19,mark 20 1 6,mark 21 1 11,mark 22 1 9,
   mark 23 1 25,mark 24 1 4,mark 25 1 20,mark 26 1 11,
   mark 27 1 19,mark 28 1 10,mark 29 1 33,mark 31 1 30,
   mark 32 1 16,mark 33 1 19,mark 34 1 15,mark 35 1 28,
   mark 36 1 6,mark 37 1 36,mark 38 1 17,mark 39 1 26,
   mark 40 1 12,mark 41 1 48,mark 42 1 1,mark 43 1 43,
   mark 44 1 18,mark 45 1 21,mark 46 1 21,mark 47 1 53,
   mark 48 1 8,mark 49 1 46,mark 50 1 15,mark 51 1 32,
   mark 52 1 22,mark 53 1 5,pin 225 2 719]
theorem band14 : FiniteCuts19227.Band 14 14 1420 1459 :=
  MinimumWindow.bands (h:=1520) rows14 [9,10,11,12,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53]
    11 33 727 [1459]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

private def rows15 : List Row :=
  [mark 32 1 3,mark 33 1 19,mark 34 1 15,mark 35 1 28,
   mark 36 1 6,mark 37 1 36,mark 38 1 17,mark 39 1 26,
   mark 40 1 12,mark 41 1 48,mark 42 1 1,mark 43 1 43,
   mark 44 1 18,mark 45 1 21,mark 46 1 21,mark 47 1 53,
   mark 48 1 8,mark 49 1 46,mark 50 1 15,mark 51 1 32,
   mark 52 1 22,mark 53 1 60,mark 54 1 9,mark 55 1 42,
   mark 56 1 20,mark 57 1 35,mark 58 1 27,mark 59 1 67,
   mark 15 2 12,mark 16 2 8,mark 17 2 18,mark 18 2 3,
   mark 19 2 19,mark 20 2 6,mark 21 2 11,mark 22 2 9,
   mark 23 2 25,mark 24 2 4,mark 25 2 20,mark 26 2 11,
   mark 27 2 19,mark 28 2 10,mark 29 2 33,mark 31 2 30,
   mark 32 2 14,pin 225 3 464,pin 225 4 3]
theorem band15 : FiniteCuts19227.Band 15 15 1420 1459 :=
  MinimumWindow.bands (h:=1522) rows15 [9,10,11,12,13,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59]
    11 266 494 [1440,1459]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

private def rows16 : List Row :=
  [mark 32 1 8,mark 33 1 19,mark 34 1 15,mark 35 1 28,
   mark 36 1 6,mark 37 1 36,mark 38 1 17,mark 39 1 26,
   mark 40 1 12,mark 41 1 48,mark 42 1 1,mark 43 1 43,
   mark 44 1 18,mark 45 1 21,mark 46 1 21,mark 47 1 53,
   mark 48 1 8,mark 49 1 46,mark 50 1 15,mark 51 1 32,
   mark 52 1 22,mark 53 1 60,mark 54 1 9,mark 55 1 42,
   mark 56 1 20,mark 57 1 35,mark 58 1 27,mark 59 1 69,
   mark 15 2 7,mark 16 2 8,mark 17 2 18,mark 18 2 3,
   mark 19 2 19,mark 20 2 6,mark 21 2 11,mark 22 2 9,
   mark 23 2 25,mark 24 2 4,mark 25 2 20,mark 26 2 11,
   mark 27 2 19,mark 28 2 10,mark 29 2 33,mark 31 2 30,
   mark 32 2 9,pin 225 3 465]
theorem band16 : FiniteCuts19227.Band 16 16 1420 1459 :=
  MinimumWindow.bands (h:=1522) rows16 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59]
    12 266 494 [1440,1459]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

end JSP233.FusionWindow
