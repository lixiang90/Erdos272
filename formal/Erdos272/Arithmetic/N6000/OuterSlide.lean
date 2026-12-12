module

public import Erdos272.Certificates.N6000.SlideBands

@[expose] public section
namespace JSP233.SlideWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows40 : List Row :=
  [mark 100 1 525,mark 225 1 1900,mark 75 2 58,mark 80 2 223,
   mark 90 2 500,mark 100 2 28,mark 65 3 60,mark 70 3 166,
   mark 75 3 179,mark 60 4 89,mark 65 4 154,mark 55 5 99,
   mark 60 5 63,mark 50 6 31,mark 55 6 67,mark 50 7 71,
   mark 50 8 38,mark 45 9 24,mark 50 9 5,mark 45 11 2,
   pin 35 11 43,pin 40 9 97,pin 45 9 106]
theorem band40 : FiniteCuts19227.Band 40 44 6000 6499 :=
  bands (h:=4850) rows40 [23,24,25,26,27,28,29,31,32,33,35,40,45,50,55,60,65,70,75,80,90,100]
    2366 428 [6082,6192,6320,6468,6499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows45 : List Row :=
  [mark 100 1 495,mark 225 1 1900,mark 75 2 27,mark 80 2 223,
   mark 90 2 500,mark 100 2 59,mark 70 3 147,mark 75 3 210,
   mark 60 4 10,mark 65 4 213,mark 70 4 20,mark 55 5 20,
   mark 60 5 143,mark 55 6 109,mark 50 7 14,mark 55 7 38,
   mark 50 8 62,mark 50 9 26,mark 50 10 30,mark 50 11 14,
   pin 40 12 30,pin 40 17 18,pin 45 11 52]
theorem band45 : FiniteCuts19227.Band 45 54 6000 6499 :=
  bands (h:=4850) rows45 [26,27,28,29,31,32,33,34,35,36,37,38,40,41,43,45,50,55,60,65,70,75,80,90,100]
    4850 0 [6258,6499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows55 : List Row :=
  [mark 100 1 465,mark 225 1 1900,mark 80 2 199,mark 90 2 500,
   mark 100 2 88,mark 70 3 112,mark 75 3 236,mark 80 3 25,
   mark 65 4 173,mark 70 4 55,mark 60 5 76,mark 65 5 40,
   mark 55 6 32,mark 60 6 77,mark 55 7 20]
theorem band55 : FiniteCuts19227.Band 55 67 6000 6499 :=
  bands (h:=4850) rows55 [35,41,45,46,47,48,49,50,51,52,53,55,60,65,70,75,80,90,100]
    4850 0 [6499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.SlideWindow
