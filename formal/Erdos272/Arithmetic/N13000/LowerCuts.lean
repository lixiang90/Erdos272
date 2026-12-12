module

public import Erdos272.Certificates.N13000.DivisorBands

@[expose] public section
namespace JSP233.DivisorWindow
open AnchorWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows35 : List AnchorWindow.Row :=
  [mark 1 5150,mark 2 1717,mark 3 795,mark 4 477,
   mark 5 151,mark 6 108,pin 30 10 69,pin 35 10 84,
   pin 40 10 97,pin 45 8 110,pin 50 8 123,pin 55 5 116,
   pin 55 8 21,pin 60 5 151,pin 65 5 164,pin 70 5 177,
   pin 75 5 191,pin 80 5 204,pin 85 3 218,pin 90 3 37]
theorem band35 : FiniteCuts19227.Band 35 38 13000 13905 :=
  bands (h:=10300) rows35 [25,30,35,40,45,50,55,60,65,70,75,80,85,90]
    [13168,13369,13596,13846,13905]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows39 : List AnchorWindow.Row :=
  [mark 1 5150,mark 2 1717,mark 3 859,mark 4 515,
   mark 5 274,mark 6 196,mark 7 147,pin 25 15 14,
   pin 30 15 14,pin 35 15 83,pin 40 12 97,pin 45 12 110,
   pin 50 8 123,pin 55 8 138,pin 60 8 151,pin 65 5 52,
   pin 65 8 112,pin 70 5 177,pin 75 5 191]
theorem band39 : FiniteCuts19227.Band 39 42 13000 13905 :=
  bands (h:=10300) rows39 [25,30,35,40,45,50,55,60,65,70,75]
    [13120,13262,13431,13620,13832,13905]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows43 : List AnchorWindow.Row :=
  [mark 1 5151,mark 2 1717,mark 3 859,mark 4 515,
   mark 5 321,mark 6 230,mark 7 172,mark 8 70,
   mark 9 56,pin 25 18 38,pin 35 18 83,pin 40 18 97,
   pin 45 10 110,pin 50 8 123,pin 55 8 137,pin 60 8 152,
   pin 65 8 164,pin 70 5 136]
theorem band43 : FiniteCuts19227.Band 43 46 13000 13905 :=
  bands (h:=10300) rows43 [25,30,35,40,45,50,55,60,65,70]
    [13068,13153,13255,13372,13510,13668,13844,13905]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows47 : List AnchorWindow.Row :=
  [mark 1 5150,mark 2 1717,mark 3 859,mark 4 515,
   mark 5 344,mark 6 246,mark 7 184,mark 8 106,
   mark 9 85,mark 10 1,pin 25 22 111,pin 40 12 60,
   pin 40 15 38,pin 45 12 110,pin 50 10 123,pin 55 10 137,
   pin 60 8 151,pin 65 8 164,pin 70 8 19]
theorem band47 : FiniteCuts19227.Band 47 49 13000 13905 :=
  bands (h:=10300) rows47 [25,30,35,40,45,50,55,60,65,70]
    [13140,13320,13532,13776,13905]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows50 : List AnchorWindow.Row :=
  [mark 1 5150,mark 2 1717,mark 3 859,mark 4 515,
   mark 5 344,mark 6 246,mark 7 184,mark 8 125,
   mark 9 7,mark 10 45,mark 11 36,pin 25 25 112,
   pin 30 25 16,pin 40 22 4,pin 45 15 110,pin 50 10 123,
   pin 55 10 137,pin 60 10 151,pin 65 8 164]
theorem band50 : FiniteCuts19227.Band 50 52 13000 13905 :=
  bands (h:=10300) rows50 [25,30,35,40,45,50,55,60,65]
    [13098,13218,13368,13548,13768,13905]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.DivisorWindow
