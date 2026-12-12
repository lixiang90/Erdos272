module

public import Erdos272.Certificates.N15853.DenseBands

@[expose] public section
namespace JSP233.FringeWindow
open AnchorWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows45 : List AnchorWindow.Row :=
  [mark 1 5550,mark 2 1850,mark 3 926,mark 4 555,
   mark 5 347,mark 6 248,mark 7 186,mark 8 104,
   mark 9 83,mark 10 37,pin 25 22 95,pin 33 18 10,
   pin 37 18 72,pin 41 12 82,pin 45 12 89,pin 49 10 99,
   pin 53 10 106,pin 57 8 116,pin 61 8 123,pin 65 8 134,
   pin 69 5 141]
theorem band45 : FiniteCuts19227.Band 45 46 13906 15852 :=
  DenseWindow.bands (h:=11100) rows45 [25,29,33,37,41,45,49,53,57,61,65,69]
    [13980,14072,14190,14328,14494,14694,14920,15168,15428,15695,15852]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows47 : List AnchorWindow.Row :=
  [mark 1 5550,mark 2 1850,mark 3 925,mark 4 555,
   mark 5 370,mark 6 265,mark 7 199,mark 8 126,
   mark 9 101,mark 10 54,mark 11 31,pin 25 22 117,
   pin 37 15 38,pin 37 18 34,pin 41 12 54,pin 41 15 28,
   pin 45 12 89,pin 49 10 98,pin 53 10 106,pin 57 10 115,
   pin 61 8 123,pin 65 8 133]
theorem band47 : FiniteCuts19227.Band 47 48 13906 15852 :=
  DenseWindow.bands (h:=11100) rows47 [25,29,33,37,41,45,49,53,57,61,65]
    [13967,14040,14139,14260,14405,14580,14784,15012,15255,15512,15764,15852]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows49 : List AnchorWindow.Row :=
  [mark 1 5550,mark 2 1850,mark 3 925,mark 4 556,
   mark 5 371,mark 6 265,mark 7 199,mark 8 133,
   mark 9 107,mark 10 65,mark 11 16,mark 12 26,
   pin 25 25 124,pin 28 25 12,pin 37 22 16,pin 40 15 34,
   pin 40 18 27,pin 43 12 64,pin 46 12 69,pin 49 12 75,
   pin 52 10 78,pin 55 10 84,pin 58 10 89,pin 61 8 93,
   pin 64 8 99]
theorem band49 : FiniteCuts19227.Band 49 50 13906 15852 :=
  DenseWindow.bands (h:=11100) rows49 [25,28,31,34,37,40,43,46,49,52,55,58,61,64]
    [13965,14042,14144,14272,14429,14616,14836,15084,15350,15624,15852]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows51 : List AnchorWindow.Row :=
  [mark 1 5550,mark 2 1850,mark 3 926,mark 4 555,
   mark 5 371,mark 6 265,mark 7 199,mark 8 140,
   mark 9 112,mark 10 76,mark 11 63,mark 12 13,
   pin 25 25 130,pin 28 25 16,pin 31 25 6,pin 40 15 60,
   pin 43 15 64,pin 46 12 69,pin 49 12 75,pin 52 12 78,
   pin 55 10 84,pin 58 10 89,pin 61 8 93,pin 64 8 42]
theorem band51 : FiniteCuts19227.Band 51 52 13906 15852 :=
  DenseWindow.bands (h:=11100) rows51 [25,28,31,34,37,40,43,46,49,52,55,58,61,64]
    [13959,14025,14112,14221,14357,14524,14722,14952,15210,15488,15772,15852]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.FringeWindow
