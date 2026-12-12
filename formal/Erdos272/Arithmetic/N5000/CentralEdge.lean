module

public import Erdos272.Certificates.N5000.EdgeBands

@[expose] public section
namespace JSP233.EdgeWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows29 : List Row :=
  [mark 70 1 35,mark 75 1 236,mark 80 1 223,mark 90 1 500,
   mark 100 1 553,mark 225 1 460,mark 50 2 3,mark 55 2 165,
   mark 60 2 152,mark 65 2 213,mark 70 2 132,mark 40 3 47,
   mark 45 3 131,mark 50 3 141,mark 40 4 199,mark 40 5 4,
   pin 225 5 641]
theorem band29 : FiniteCuts19227.Band 29 29 5000 5599 :=
  bands (h:=4050) rows29 [17,19,21,22,23,24,25,26,27,40,45,50,55,60,65,70,75,80,90,100]
    1245 776 [5022,5049,5082,5119,5160,5206,5256,5312,5373,5434,5496,5556,5599]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows30 : List Row :=
  [mark 70 1 16,mark 75 1 236,mark 80 1 223,mark 90 1 500,
   mark 100 1 553,mark 225 1 488,mark 55 2 141,mark 60 2 152,
   mark 65 2 213,mark 70 2 151,mark 40 3 29,mark 45 3 131,
   mark 50 3 143,mark 55 3 25,mark 40 4 183,mark 40 5 28,
   pin 225 5 613]
theorem band30 : FiniteCuts19227.Band 30 30 5000 5599 :=
  bands (h:=4050) rows30 [18,19,21,22,23,24,25,26,27,28,40,45,50,55,60,65,70,75,80,90,100]
    1278 743 [5025,5060,5100,5146,5200,5259,5324,5392,5460,5532,5599]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows31 : List Row :=
  [mark 75 1 222,mark 80 1 223,mark 90 1 500,mark 100 1 553,
   mark 225 1 494,mark 55 2 120,mark 60 2 152,mark 65 2 213,
   mark 70 2 166,mark 75 2 14,mark 45 3 131,mark 50 3 143,
   mark 55 3 45,mark 40 4 191,mark 45 4 1,mark 40 5 14,
   pin 225 5 606]
theorem band31 : FiniteCuts19227.Band 31 31 5000 5599 :=
  bands (h:=4050) rows31 [19,22,23,24,25,26,27,28,29,40,45,50,55,60,65,70,75,80,90,100]
    1289 735 [5041,5090,5150,5220,5300,5388,5480,5571,5599]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.EdgeWindow
