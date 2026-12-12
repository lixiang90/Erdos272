module

public import Erdos272.Certificates.N5000.EdgeBands

@[expose] public section
namespace JSP233.EdgeWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows32 : List Row :=
  [mark 75 1 126,mark 80 1 223,mark 90 1 500,mark 100 1 553,
   mark 225 1 624,mark 55 2 1,mark 60 2 152,mark 65 2 213,
   mark 70 2 166,mark 75 2 111,mark 45 3 21,mark 50 3 143,
   mark 55 3 165,mark 40 4 73,mark 45 4 111,mark 40 5 124,
   mark 40 6 9,pin 225 6 477]
theorem band32 : FiniteCuts19227.Band 32 32 5000 5599 :=
  bands (h:=4050) rows32 [19,21,23,24,25,26,27,28,29,40,45,50,55,60,65,70,75,80,90,100]
    1481 608 [5044,5097,5164,5240,5320,5406,5496,5592,5599]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows33 : List Row :=
  [mark 75 1 73,mark 80 1 223,mark 90 1 500,mark 100 1 553,
   mark 225 1 647,mark 60 2 133,mark 65 2 213,mark 70 2 166,
   mark 75 2 164,mark 50 3 120,mark 55 3 165,mark 60 3 20,
   mark 40 4 39,mark 45 4 131,mark 50 4 24,mark 40 5 116,
   mark 40 6 21,pin 225 6 454]
theorem band33 : FiniteCuts19227.Band 33 34 5000 5599 :=
  bands (h:=4050) rows33 [19,21,22,23,25,26,27,28,29,31,40,45,50,55,60,65,70,75,80,90,100]
    1537 580 [5016,5040,5068,5104,5144,5190,5244,5304,5366,5430,5500,5568,5599]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows35 : List Row :=
  [mark 80 1 190,mark 90 1 500,mark 100 1 553,mark 225 1 764,
   mark 60 2 11,mark 65 2 213,mark 70 2 166,mark 75 2 236,
   mark 80 2 34,mark 50 3 2,mark 55 3 165,mark 60 3 142,
   mark 45 4 61,mark 50 4 142,mark 40 5 32,mark 45 5 71,
   mark 40 6 87,mark 40 7 12,mark 40 8 11,pin 225 7 337]
theorem band35 : FiniteCuts19227.Band 35 37 5000 5599 :=
  bands (h:=4050) rows35 [20,21,22,23,24,25,26,27,28,29,31,32,33,40,45,50,55,60,65,70,75,80,90,100]
    1791 452 [5020,5046,5076,5115,5160,5211,5268,5332,5400,5472,5544,5599]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.EdgeWindow
