module

public import Erdos272.Certificates.N7000.TripleBands

@[expose] public section
namespace JSP233.TripleWindow
open TripleWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows43 : List Row :=
  [mark 225 1 2825,mark 90 2 321,mark 100 2 514,mark 225 2 107,
   mark 75 3 120,mark 80 3 211,mark 90 3 141,mark 65 4 23,
   mark 70 4 183,mark 75 4 77,mark 60 5 42,mark 65 5 147,
   mark 55 6 1,mark 60 6 115,mark 55 7 12,mark 55 8 79,
   mark 55 9 50,mark 55 10 2,pin 35 13 1,pin 40 13 83,
   pin 45 10 116,pin 50 9 129]
theorem band43 : FiniteCuts19227.Band 43 45 7000 7499 :=
  bands (h:=5650) rows43 [25,30,35,36,40,45,50,55,60,65,70,75,80,90,100]
    [7072,7164,7280,7421,7499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows46 : List Row :=
  [mark 225 1 2825,mark 90 2 321,mark 100 2 514,mark 225 2 107,
   mark 75 3 120,mark 80 3 211,mark 90 3 141,mark 65 4 23,
   mark 70 4 183,mark 75 4 77,mark 60 5 42,mark 65 5 147,
   mark 55 6 20,mark 60 6 115,mark 55 7 41,mark 55 8 79,
   mark 50 9 22,mark 55 9 4,mark 50 11 27,pin 40 16 42,
   pin 45 11 116,pin 50 11 82]
theorem band46 : FiniteCuts19227.Band 46 49 7000 7499 :=
  bands (h:=5650) rows46 [30,35,38,40,45,50,55,60,65,70,75,80,90,100]
    [7188,7428,7499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows50 : List Row :=
  [mark 225 1 2800,mark 90 2 269,mark 100 2 514,mark 225 2 133,
   mark 75 3 44,mark 80 3 211,mark 90 3 193,mark 70 4 131,
   mark 75 4 153,mark 65 5 136,mark 70 5 53,mark 60 6 101,
   mark 65 6 35,mark 60 7 56,mark 55 8 79,mark 55 9 19,
   mark 50 10 6,mark 55 10 47,mark 50 11 43,mark 50 12 6,
   pin 40 15 58,pin 45 15 71]
theorem band50 : FiniteCuts19227.Band 50 56 7000 7499 :=
  bands (h:=5650) rows50 [30,35,40,42,45,46,47,48,50,55,60,65,70,75,80,90,100]
    [7436,7499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows57 : List Row :=
  [mark 225 1 2825,mark 90 2 292,mark 100 2 514,mark 225 2 107,
   mark 75 3 62,mark 80 3 211,mark 90 3 170,mark 70 4 120,
   mark 75 4 135,mark 65 5 99,mark 70 5 63,mark 60 6 35,
   mark 65 6 72,mark 60 8 79,mark 60 9 41,mark 55 12 30,
   mark 60 12 2]
theorem band57 : FiniteCuts19227.Band 57 67 7000 7499 :=
  bands (h:=5650) rows57 [35,40,45,49,50,51,52,53,54,55,60,65,70,75,80,90,100]
    [7499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.TripleWindow
