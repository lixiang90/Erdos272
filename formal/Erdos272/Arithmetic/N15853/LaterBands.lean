module

public import Erdos272.Certificates.N15853.DenseBands

@[expose] public section
namespace JSP233.DenseWindow
open AnchorWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows57 : List AnchorWindow.Row :=
  [mark 1 6501,mark 2 2167,mark 3 1084,mark 4 651,
   mark 5 434,mark 6 310,mark 7 233,mark 8 181,
   mark 9 145,mark 10 95,mark 11 79,mark 12 57,
   mark 13 49,pin 25 30 125,pin 30 30 28,pin 35 30 11,
   pin 40 22 2,pin 45 18 111,pin 50 15 123,pin 55 12 137,
   pin 60 10 151,pin 65 10 110]
theorem band57 : FiniteCuts19227.Band 57 59 15853 17999 :=
  bands (h:=13000) rows57 [25,30,35,40,45,50,55,60,65]
    [16170,16610,17190,17893,17999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows60 : List AnchorWindow.Row :=
  [mark 1 6500,mark 2 2167,mark 3 1084,mark 4 650,
   mark 5 434,mark 6 310,mark 7 233,mark 8 181,
   mark 9 145,mark 10 118,mark 11 98,mark 12 72,
   mark 13 61,mark 15 30,pin 25 35 119,pin 30 35 31,
   pin 35 30 18,pin 40 25 8,pin 45 22 58,pin 50 15 124,
   pin 55 15 137,pin 60 12 152,pin 65 10 11]
theorem band60 : FiniteCuts19227.Band 60 62 15853 17999 :=
  bands (h:=13000) rows60 [25,30,35,40,45,50,55,60,65]
    [16184,16646,17250,17992,17999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows63 : List AnchorWindow.Row :=
  [mark 1 6500,mark 2 2167,mark 3 1084,mark 4 650,
   mark 5 434,mark 6 310,mark 7 233,mark 8 181,
   mark 9 145,mark 10 119,mark 11 99,mark 12 56,
   mark 13 62,mark 14 54,pin 25 35 132,pin 30 35 32,
   pin 35 35 29,pin 40 30 11,pin 45 22 9,pin 50 18 107,
   pin 55 15 137,pin 60 12 151]
theorem band63 : FiniteCuts19227.Band 63 66 15853 17999 :=
  bands (h:=13000) rows63 [25,30,35,40,45,50,55,60]
    [16131,16529,17068,17756,17999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows67 : List AnchorWindow.Row :=
  [mark 1 6336,mark 2 2167,mark 3 1084,mark 4 650,
   mark 5 434,mark 6 224,mark 7 233,mark 8 181,
   mark 9 145,mark 10 119,mark 11 99,mark 12 84,
   mark 13 72,mark 14 62,mark 17 40,pin 25 35 152,
   pin 30 35 40,pin 35 35 35,pin 40 30 23,pin 45 25 14,
   pin 50 22 29,pin 55 18 137,pin 60 15 66]
theorem band67 : FiniteCuts19227.Band 67 71 15853 17999 :=
  bands (h:=13000) rows67 [25,30,35,40,45,50,55,60,65]
    [16196,16692,17358,17999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows72 : List AnchorWindow.Row :=
  [mark 1 6324,mark 2 2167,mark 3 1084,mark 4 651,
   mark 5 434,mark 6 146,mark 7 233,mark 8 181,
   mark 9 145,mark 10 74,mark 12 84,mark 13 72,
   mark 14 62,mark 15 55,mark 17 43,pin 25 35 172,
   pin 30 35 53,pin 35 35 43,pin 40 35 35,pin 45 30 18,
   pin 55 18 38,pin 55 22 52,pin 60 18 9]
theorem band72 : FiniteCuts19227.Band 72 76 15853 17999 :=
  bands (h:=13000) rows72 [25,30,35,40,45,50,55,60,65,70]
    [16748,17995,17999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.DenseWindow
