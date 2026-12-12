module

public import Erdos272.Certificates.N13000.DivisorBands

@[expose] public section
namespace JSP233.DivisorWindow
open AnchorWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows53 : List AnchorWindow.Row :=
  [mark 1 5150,mark 2 1717,mark 3 859,mark 4 516,
   mark 5 344,mark 6 246,mark 7 184,mark 8 138,
   mark 9 110,mark 10 76,pin 25 30 117,pin 30 25 15,
   pin 45 15 110,pin 50 12 124,pin 55 10 3,pin 55 12 135,
   pin 60 10 151,pin 65 8 52]
theorem band53 : FiniteCuts19227.Band 53 55 13000 13905 :=
  bands (h:=10300) rows53 [25,30,35,40,45,50,55,60,65]
    [13080,13183,13312,13469,13662,13890,13905]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows56 : List AnchorWindow.Row :=
  [mark 1 5150,mark 2 1717,mark 3 859,mark 4 516,
   mark 5 344,mark 6 246,mark 7 184,mark 8 144,
   mark 9 115,mark 10 7,mark 11 67,mark 12 45,
   pin 25 30 120,pin 30 30 27,pin 35 30 10,pin 45 18 37,
   pin 50 15 123,pin 55 12 137,pin 60 10 151]
theorem band56 : FiniteCuts19227.Band 56 58 13000 13905 :=
  bands (h:=10300) rows56 [25,30,35,40,45,50,55,60]
    [13092,13216,13375,13570,13803,13905]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows59 : List AnchorWindow.Row :=
  [mark 1 5150,mark 2 1717,mark 3 859,mark 4 516,
   mark 5 344,mark 6 246,mark 7 184,mark 8 123,
   mark 9 115,mark 10 80,mark 11 42,mark 14 16,
   pin 25 35 118,pin 30 35 29,pin 35 30 22,pin 50 15 103,
   pin 55 12 137,pin 60 10 151]
theorem band59 : FiniteCuts19227.Band 59 61 13000 13905 :=
  bands (h:=10300) rows59 [25,30,35,40,45,50,55,60]
    [13140,13331,13570,13864,13905]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows62 : List AnchorWindow.Row :=
  [mark 1 5131,mark 2 1717,mark 3 859,mark 4 515,
   mark 5 344,mark 6 246,mark 7 184,mark 8 144,
   mark 9 115,mark 10 49,mark 12 56,mark 13 32,
   pin 25 35 126,pin 30 35 31,pin 35 35 27,pin 40 30 8,
   pin 55 15 137,pin 60 12 132]
theorem band62 : FiniteCuts19227.Band 62 65 13000 13905 :=
  bands (h:=10300) rows62 [25,30,35,40,45,50,55,60]
    [13180,13420,13730,13905]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows66 : List AnchorWindow.Row :=
  [mark 1 5150,mark 2 1717,mark 3 859,mark 4 515,
   mark 5 279,mark 6 246,mark 7 184,mark 8 144,
   mark 9 115,mark 11 79,mark 12 67,mark 13 21,
   mark 16 18,pin 25 35 148,pin 30 35 37,pin 35 35 33,
   pin 40 30 22,pin 55 18 44,pin 60 15 86]
theorem band66 : FiniteCuts19227.Band 66 70 13000 13905 :=
  bands (h:=10300) rows66 [25,30,35,40,45,50,55,60]
    [13335,13776,13905]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.DivisorWindow
