module

public import Erdos272.Certificates.N15853.DenseBands

@[expose] public section
namespace JSP233.FringeWindow
open AnchorWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows59 : List AnchorWindow.Row :=
  [mark 1 5501,mark 2 1834,mark 3 917,mark 4 550,
   mark 5 367,mark 6 262,mark 7 197,mark 8 153,
   mark 9 123,mark 10 95,mark 11 46,mark 12 54,
   mark 14 25,pin 25 35 133,pin 27 35 15,pin 29 35 14,
   pin 31 30 12,pin 33 30 12,pin 35 30 9,pin 37 30 6,
   pin 47 15 15,pin 49 15 50,pin 51 15 52,pin 53 12 54,
   pin 55 12 56,pin 57 12 59,pin 59 10 61]
theorem band59 : FiniteCuts19227.Band 59 61 13906 15852 :=
  DenseWindow.bands (h:=11000) rows59 [25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59]
    [14016,14160,14351,14586,14876,15210,15579,15852]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows62 : List AnchorWindow.Row :=
  [mark 1 5451,mark 2 1817,mark 3 899,mark 4 546,
   mark 5 364,mark 6 260,mark 7 195,mark 8 152,
   mark 9 122,mark 10 100,mark 11 83,mark 13 50,
   mark 14 6,mark 16 12,pin 25 35 138,pin 28 35 21,
   pin 31 35 21,pin 34 35 19,pin 37 30 14,pin 40 25 7,
   pin 49 18 18,pin 52 15 78,pin 55 12 84,pin 58 12 80]
theorem band62 : FiniteCuts19227.Band 62 65 13906 15852 :=
  DenseWindow.bands (h:=10900) rows62 [25,28,31,34,37,40,43,46,49,52,55,58]
    [13936,13983,14042,14123,14224,14352,14514,14704,14936,15196,15476,15768,15852]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows66 : List AnchorWindow.Row :=
  [mark 1 5450,mark 2 1817,mark 3 909,mark 4 422,
   mark 5 364,mark 6 260,mark 7 195,mark 8 112,
   mark 9 122,mark 10 100,mark 11 83,mark 13 60,
   mark 14 52,mark 17 16,pin 25 35 152,pin 29 35 33,
   pin 33 35 29,pin 37 35 24,pin 41 30 15,pin 49 22 22,
   pin 53 18 37,pin 57 15 76]
theorem band66 : FiniteCuts19227.Band 66 70 13906 15852 :=
  DenseWindow.bands (h:=10900) rows66 [25,29,33,37,41,45,49,53,57,61]
    [14040,14220,14457,14750,15104,15498,15852]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.FringeWindow
