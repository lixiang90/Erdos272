module

public import Erdos272.Certificates.N11000.SourceBands

@[expose] public section
namespace JSP233.SourceWindow
open AnchorWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows45 : List AnchorWindow.Row :=
  [mark 1 4401,mark 2 1467,mark 3 734,mark 4 441,
   mark 5 294,mark 6 210,mark 7 158,mark 8 61,
   mark 10 23,mark 11 11,pin 40 10 97,pin 45 10 110,
   pin 50 10 123,pin 55 8 137,pin 60 8 151,pin 65 8 94]
theorem band45 : FiniteCuts19227.Band 45 47 11000 11999 :=
  bands (h:=8800) rows45 [30,35,40,45,50,55,60,65]
    [11068,11152,11259,11390,11543,11716,11908,11999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows48 : List AnchorWindow.Row :=
  [mark 1 4401,mark 2 1467,mark 3 734,mark 4 440,
   mark 5 294,mark 6 210,mark 7 138,mark 8 106,
   mark 9 85,mark 10 1,mark 13 17,pin 40 12 77,
   pin 45 10 110,pin 50 10 123,pin 55 10 137,pin 60 8 151]
theorem band48 : FiniteCuts19227.Band 48 50 11000 11999 :=
  bands (h:=8800) rows48 [30,35,40,45,50,55,60]
    [11096,11220,11368,11550,11757,11985,11999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows51 : List AnchorWindow.Row :=
  [mark 1 4250,mark 2 1417,mark 3 709,mark 4 426,
   mark 5 284,mark 6 203,mark 7 152,mark 8 105,
   mark 9 44,mark 11 35,pin 45 12 110,pin 50 12 123,
   pin 55 10 137,pin 60 8 118]
theorem band51 : FiniteCuts19227.Band 51 54 11000 11999 :=
  bands (h:=8500) rows51 [30,35,40,45,50,55,60]
    [11128,11280,11454,11648,11856,11999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows55 : List AnchorWindow.Row :=
  [mark 1 4251,mark 2 1417,mark 3 709,mark 4 425,
   mark 5 284,mark 6 203,mark 7 152,mark 8 103,
   mark 10 78,mark 11 65,mark 15 22,mark 16 20,
   mark 17 15,pin 50 12 87,pin 50 15 37,pin 55 12 137]
theorem band55 : FiniteCuts19227.Band 55 60 11000 11999 :=
  bands (h:=8500) rows55 [35,40,45,50,55]
    [11308,11658,11999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows61 : List AnchorWindow.Row :=
  [mark 1 4251,mark 2 1417,mark 3 709,mark 4 426,
   mark 5 277,mark 6 203,mark 7 152,mark 8 119,
   mark 9 49,mark 11 65,mark 12 55,mark 13 5,
   mark 16 18,pin 55 15 131]
theorem band61 : FiniteCuts19227.Band 61 67 11000 11999 :=
  bands (h:=8500) rows61 [40,45,50,55]
    [11999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.SourceWindow
