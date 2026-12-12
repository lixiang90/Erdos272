module

public import Erdos272.Certificates.N5000.EdgeBands

@[expose] public section
namespace JSP233.EdgeWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows26 : List Row :=
  [mark 60 1 130,mark 65 1 213,mark 70 1 166,mark 75 1 236,
   mark 80 1 223,mark 90 1 500,mark 100 1 553,mark 40 2 189,
   mark 45 2 131,mark 50 2 143,mark 55 2 165,mark 60 2 22,
   mark 40 3 109,pin 225 3 878,pin 225 4 222]
theorem band26 : FiniteCuts19227.Band 26 26 5000 5599 :=
  bands (h:=4050) rows26 [17,20,21,22,23,24,40,45,50,55,60,65,70,75,80,90,100]
    820 1205 [5029,5064,5106,5153,5208,5265,5328,5400,5472,5544,5599]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows27 : List Row :=
  [mark 65 1 75,mark 70 1 166,mark 75 1 236,mark 80 1 223,
   mark 90 1 500,mark 100 1 553,mark 225 1 253,mark 45 2 73,
   mark 50 2 143,mark 55 2 165,mark 60 2 152,mark 65 2 139,
   mark 40 3 254,mark 45 3 59,mark 40 4 24,pin 225 4 848]
theorem band27 : FiniteCuts19227.Band 27 27 5000 5599 :=
  bands (h:=4050) rows27 [17,19,21,22,23,24,25,40,45,50,55,60,65,70,75,80,90,100]
    1051 972 [5028,5060,5099,5144,5194,5250,5310,5375,5440,5504,5572,5599]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows28 : List Row :=
  [mark 65 1 73,mark 70 1 166,mark 75 1 236,mark 80 1 223,
   mark 90 1 500,mark 100 1 553,mark 225 1 264,mark 45 2 55,
   mark 50 2 143,mark 55 2 165,mark 60 2 152,mark 65 2 141,
   mark 40 3 257,mark 45 3 77,mark 40 4 11,pin 225 4 837]
theorem band28 : FiniteCuts19227.Band 28 28 5000 5599 :=
  bands (h:=4050) rows28 [17,20,22,23,24,25,26,40,45,50,55,60,65,70,75,80,90,100]
    1061 961 [5020,5046,5075,5112,5152,5200,5252,5309,5370,5432,5499,5562,5599]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.EdgeWindow
