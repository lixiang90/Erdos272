module

public import Erdos272.Certificates.N5000.EdgeBands

@[expose] public section
namespace JSP233.EdgeWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows22 : List Row :=
  [mark 40 1 318,mark 45 1 131,mark 50 1 143,mark 55 1 165,
   mark 60 1 152,mark 65 1 213,mark 70 1 166,mark 75 1 236,
   mark 80 1 223,mark 90 1 272,mark 40 2 29,pin 225 2 1881]
theorem band22 : FiniteCuts19227.Band 22 23 5000 5599 :=
  bands (h:=4050) rows22 [15,17,18,19,20,40,45,50,55,60,65,70,75,80,90]
    112 1913 [5049,5109,5180,5264,5356,5456,5562,5599]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows24 : List Row :=
  [mark 55 1 102,mark 60 1 152,mark 65 1 213,mark 70 1 166,
   mark 75 1 236,mark 80 1 223,mark 90 1 500,mark 100 1 424,
   mark 40 2 327,mark 45 2 131,mark 50 2 143,mark 55 2 63,
   pin 225 3 1229]
theorem band24 : FiniteCuts19227.Band 24 24 5000 5599 :=
  bands (h:=4050) rows24 [16,19,20,21,22,40,45,50,55,60,65,70,75,80,90,100]
    698 1327 [5066,5144,5236,5332,5434,5541,5599]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows25 : List Row :=
  [mark 55 1 46,mark 60 1 152,mark 65 1 213,mark 70 1 166,
   mark 75 1 236,mark 80 1 223,mark 90 1 500,mark 100 1 465,
   mark 40 2 273,mark 45 2 131,mark 50 2 143,mark 55 2 120,
   mark 40 3 30,pin 225 3 1189]
theorem band25 : FiniteCuts19227.Band 25 25 5000 5599 :=
  bands (h:=4050) rows25 [16,18,19,20,21,22,23,40,45,50,55,60,65,70,75,80,90,100]
    737 1286 [5049,5110,5180,5260,5346,5441,5536,5599]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.EdgeWindow
