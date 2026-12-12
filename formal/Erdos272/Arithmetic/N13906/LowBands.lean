module

public import Erdos272.Certificates.N15853.DenseBands

@[expose] public section
namespace JSP233.FringeWindow
open AnchorWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows36 : List AnchorWindow.Row :=
  [mark 1 5551,mark 2 1850,mark 3 838,mark 4 503,
   mark 5 219,mark 6 157,mark 7 118,pin 25 12 50,
   pin 29 12 55,pin 33 10 64,pin 37 10 72,pin 41 10 82,
   pin 45 8 89,pin 49 8 99,pin 53 8 106,pin 57 8 115,
   pin 61 5 123,pin 65 5 133,pin 69 5 141,pin 73 5 149,
   pin 77 3 7,pin 77 5 152,pin 81 3 167,pin 85 3 175]
theorem band36 : FiniteCuts19227.Band 36 38 13906 15852 :=
  DenseWindow.bands (h:=11100) rows36 [25,29,33,37,41,45,49,53,57,61,65,69,73,77,81,85]
    [13981,14076,14190,14322,14472,14645,14832,15035,15242,15452,15652,15840,15852]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows39 : List AnchorWindow.Row :=
  [mark 1 5550,mark 2 1851,mark 3 925,mark 4 555,
   mark 5 281,mark 6 201,mark 7 151,mark 8 63,
   pin 25 15 62,pin 29 15 5,pin 33 15 63,pin 37 12 72,
   pin 41 12 81,pin 45 10 89,pin 49 8 98,pin 53 8 107,
   pin 57 8 115,pin 61 8 123,pin 65 5 86,pin 65 8 47,
   pin 69 5 141,pin 73 5 149,pin 77 5 158]
theorem band39 : FiniteCuts19227.Band 39 41 13906 15852 :=
  DenseWindow.bands (h:=11100) rows39 [25,29,33,37,41,45,49,53,57,61,65,69,73,77]
    [13950,14008,14076,14160,14256,14376,14512,14665,14837,15022,15213,15408,15602,15786,15852]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows42 : List AnchorWindow.Row :=
  [mark 1 5551,mark 2 1850,mark 3 925,mark 4 555,
   mark 5 319,mark 6 228,mark 7 171,mark 8 84,
   mark 9 67,pin 25 18 88,pin 31 18 10,pin 34 15 51,
   pin 37 15 54,pin 40 12 61,pin 43 10 64,pin 46 10 70,
   pin 49 8 1,pin 49 10 75,pin 52 8 79,pin 55 8 84,
   pin 58 8 90,pin 61 8 93,pin 64 8 100,pin 67 5 103,
   pin 70 5 109,pin 73 5 101]
theorem band42 : FiniteCuts19227.Band 42 44 13906 15852 :=
  DenseWindow.bands (h:=11100) rows42 [25,28,31,34,37,40,43,46,49,52,55,58,61,64,67,70,73]
    [13920,13943,13970,14001,14040,14088,14146,14216,14300,14400,14520,14655,14804,14972,15150,15330,15516,15696,15852]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.FringeWindow
