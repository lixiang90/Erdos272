module

public import Erdos272.Certificates.N3400.CoverBands

@[expose] public section
namespace JSP233.CoverWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows18 : List Row :=
  [mark 50 1 128,mark 55 1 165,mark 60 1 152,mark 65 1 213,
   mark 70 1 166,mark 75 1 236,mark 80 1 223,mark 90 1 350,
   mark 40 2 393,mark 45 2 131,mark 50 2 16,pin 225 3 1034]
theorem band18 : FiniteCuts19227.Band 18 21 3400 3999 :=
  bands (h:=3280) rows18 [11,13,14,15,16,40,45,50,55,60,65,70,75,80,90]
    593 1046 [3532,3654,3764,3857,3936,3998,3999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows22 : List Row :=
  [mark 60 1 140,mark 65 1 213,mark 70 1 166,mark 75 1 236,
   mark 80 1 223,mark 90 1 500,mark 100 1 156,mark 40 2 77,
   mark 45 2 131,mark 50 2 143,mark 55 2 165,mark 60 2 12,
   mark 40 3 271,pin 225 4 727]
theorem band22 : FiniteCuts19227.Band 22 25 3400 3999 :=
  bands (h:=3280) rows22 [13,15,16,17,18,19,20,40,45,50,55,60,65,70,75,80,90,100]
    876 763 [3546,3692,3828,3952,3999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.CoverWindow
