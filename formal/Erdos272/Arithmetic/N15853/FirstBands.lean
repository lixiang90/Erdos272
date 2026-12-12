module

public import Erdos272.Certificates.N15853.DenseBands

@[expose] public section
namespace JSP233.DenseWindow
open AnchorWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows38 : List AnchorWindow.Row :=
  [mark 1 6501,mark 2 2167,mark 3 999,mark 4 599,
   mark 5 304,mark 6 218,mark 7 163,mark 8 63,
   pin 25 15 34,pin 30 12 69,pin 35 12 83,pin 40 12 97,
   pin 45 10 110,pin 50 8 123,pin 55 8 137,pin 60 8 151,
   pin 65 8 164,pin 70 5 177,pin 75 5 191,pin 80 5 204,
   pin 85 3 218,pin 90 3 123]
theorem band38 : FiniteCuts19227.Band 38 41 15853 17999 :=
  bands (h:=13000) rows38 [25,30,35,40,45,50,55,60,65,70,75,80,85,90]
    [16208,16660,17200,17808,17999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows42 : List AnchorWindow.Row :=
  [mark 1 6500,mark 2 2167,mark 3 1084,mark 4 650,
   mark 5 386,mark 6 276,mark 7 207,mark 8 106,
   mark 9 85,pin 25 18 70,pin 35 15 83,pin 40 15 97,
   pin 45 10 88,pin 45 12 23,pin 50 10 123,pin 55 10 137,
   pin 60 8 151,pin 65 8 164,pin 70 8 177,pin 75 5 191,
   pin 80 5 98]
theorem band42 : FiniteCuts19227.Band 42 45 15853 17999 :=
  bands (h:=13000) rows42 [25,30,35,40,45,50,55,60,65,70,75,80]
    [16190,16624,17154,17760,17999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows46 : List AnchorWindow.Row :=
  [mark 1 6501,mark 2 2167,mark 3 1084,mark 4 650,
   mark 5 434,mark 6 310,mark 7 233,mark 8 143,
   mark 9 115,mark 10 63,mark 11 52,pin 25 22 98,
   pin 35 18 83,pin 40 12 97,pin 45 12 110,pin 50 10 54,
   pin 50 12 70,pin 55 10 137,pin 60 10 151,pin 65 8 164,
   pin 70 5 1,pin 70 8 177]
theorem band46 : FiniteCuts19227.Band 46 49 15853 17999 :=
  bands (h:=13000) rows46 [25,30,35,40,45,50,55,60,65,70]
    [16146,16530,17008,17568,17999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows50 : List AnchorWindow.Row :=
  [mark 1 6500,mark 2 2167,mark 3 1084,mark 4 650,
   mark 5 434,mark 6 310,mark 7 233,mark 8 155,
   mark 9 124,mark 10 88,mark 11 74,mark 12 42,
   pin 25 25 112,pin 35 25 17,pin 40 15 18,pin 40 18 80,
   pin 45 15 110,pin 50 12 124,pin 55 12 138,pin 60 10 151,
   pin 65 8 164,pin 70 8 67]
theorem band50 : FiniteCuts19227.Band 50 53 15853 17999 :=
  bands (h:=13000) rows50 [25,30,35,40,45,50,55,60,65,70]
    [16115,16464,16910,17456,17999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows54 : List AnchorWindow.Row :=
  [mark 1 6500,mark 2 2167,mark 3 1084,mark 4 650,
   mark 5 434,mark 6 310,mark 7 233,mark 8 177,
   mark 9 141,mark 10 91,mark 11 76,mark 12 44,
   mark 14 22,pin 25 30 116,pin 30 30 18,pin 40 22 60,
   pin 45 15 110,pin 50 12 123,pin 55 12 137,pin 60 10 151,
   pin 65 8 41,pin 65 10 124]
theorem band54 : FiniteCuts19227.Band 54 56 15853 17999 :=
  bands (h:=13000) rows54 [25,30,35,40,45,50,55,60,65]
    [16194,16653,17248,17954,17999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.DenseWindow
