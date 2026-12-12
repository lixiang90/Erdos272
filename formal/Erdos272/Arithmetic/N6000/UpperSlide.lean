module

public import Erdos272.Certificates.N6000.SlideBands

@[expose] public section
namespace JSP233.SlideWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows34 : List Row :=
  [mark 100 1 525,mark 225 1 1900,mark 75 2 58,mark 80 2 223,
   mark 90 2 500,mark 100 2 28,mark 65 3 60,mark 70 3 166,
   mark 75 3 179,mark 60 4 56,mark 65 4 154,mark 55 5 56,
   mark 60 5 96,mark 55 6 52,mark 55 7 17,pin 35 7 108,
   pin 40 7 97,pin 45 6 131,pin 50 6 143,pin 55 6 42]
theorem band34 : FiniteCuts19227.Band 34 34 6000 6499 :=
  bands (h:=4850) rows34 [19,20,21,22,23,24,25,26,27,28,29,35,40,45,50,55,60,65,70,75,80,90,100]
    1656 787 [6052,6120,6200,6300,6408,6499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows35 : List Row :=
  [mark 100 1 525,mark 225 1 1900,mark 75 2 58,mark 80 2 223,
   mark 90 2 500,mark 100 2 28,mark 65 3 60,mark 70 3 166,
   mark 75 3 179,mark 60 4 89,mark 65 4 154,mark 55 5 66,
   mark 60 5 63,mark 55 6 89,mark 50 7 17,mark 55 7 11,
   mark 50 8 11,pin 35 8 108,pin 40 7 97,pin 45 7 131,
   pin 50 6 117]
theorem band35 : FiniteCuts19227.Band 35 36 6000 6499 :=
  bands (h:=4850) rows35 [20,21,22,23,24,25,26,27,28,29,35,40,45,50,55,60,65,70,75,80,90,100]
    1801 699 [6020,6045,6076,6110,6154,6208,6270,6340,6417,6499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows37 : List Row :=
  [mark 100 1 525,mark 225 1 1900,mark 75 2 58,mark 80 2 223,
   mark 90 2 500,mark 100 2 28,mark 65 3 60,mark 70 3 166,
   mark 75 3 179,mark 60 4 89,mark 65 4 154,mark 55 5 69,
   mark 60 5 63,mark 50 6 20,mark 55 6 97,mark 50 7 48,
   mark 50 8 28,pin 35 9 76,pin 35 12 2,pin 40 8 97,
   pin 45 8 131,pin 50 7 50]
theorem band37 : FiniteCuts19227.Band 37 39 6000 6499 :=
  bands (h:=4850) rows37 [21,22,23,25,26,27,28,29,31,35,40,45,50,55,60,65,70,75,80,90,100]
    2025 584 [6029,6067,6112,6164,6228,6302,6386,6480,6499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.SlideWindow
