module

public import Erdos272.Certificates.N11000.SourceBands

@[expose] public section
namespace JSP233.SourceWindow
open AnchorWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows32 : List AnchorWindow.Row :=
  [mark 1 4400,mark 2 1467,mark 3 523,mark 4 314,
   pin 30 8 69,pin 35 5 35,pin 35 8 49,pin 40 5 97,
   pin 45 5 110,pin 50 5 123,pin 55 5 137,pin 60 5 151,
   pin 65 5 164,pin 70 5 177,pin 75 3 191,pin 80 3 204,
   pin 85 3 218,pin 90 3 231]
theorem band32 : FiniteCuts19227.Band 32 34 11000 11999 :=
  bands (h:=8800) rows32 [25,30,35,40,45,50,55,60,65,70,75,80,85,90]
    [11076,11165,11270,11391,11529,11680,11840,11999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows35 : List AnchorWindow.Row :=
  [mark 1 4400,mark 2 1467,mark 3 683,mark 4 405,
   mark 5 98,mark 6 70,mark 7 31,pin 30 8 65,
   pin 35 8 83,pin 40 8 97,pin 45 5 110,pin 50 5 123,
   pin 55 5 137,pin 60 5 151,pin 65 5 164,pin 70 5 177,
   pin 75 5 191,pin 80 3 204]
theorem band35 : FiniteCuts19227.Band 35 36 11000 11999 :=
  bands (h:=8800) rows35 [25,30,35,40,45,50,55,60,65,70,75,80]
    [11130,11286,11466,11664,11880,11999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows37 : List AnchorWindow.Row :=
  [mark 1 4400,mark 2 1467,mark 3 734,mark 4 440,
   mark 5 154,mark 6 41,mark 7 82,mark 8 18,
   pin 35 8 83,pin 40 8 97,pin 45 8 110,pin 50 8 123,
   pin 55 5 137,pin 60 5 151,pin 65 5 164,pin 70 5 177,
   pin 75 5 191,pin 80 5 22]
theorem band37 : FiniteCuts19227.Band 37 38 11000 11999 :=
  bands (h:=8800) rows37 [25,30,35,40,45,50,55,60,65,70,75,80]
    [11124,11277,11454,11653,11868,11999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows39 : List AnchorWindow.Row :=
  [mark 1 4400,mark 2 1467,mark 3 734,mark 4 440,
   mark 5 190,mark 6 136,mark 7 51,pin 35 8 83,
   pin 40 8 97,pin 45 8 110,pin 50 8 123,pin 55 8 137,
   pin 60 5 151,pin 65 5 164,pin 70 5 177,pin 75 5 131]
theorem band39 : FiniteCuts19227.Band 39 40 11000 11999 :=
  bands (h:=8800) rows39 [25,30,35,40,45,50,55,60,65,70,75]
    [11115,11253,11421,11613,11826,11999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows41 : List AnchorWindow.Row :=
  [mark 1 4400,mark 2 1467,mark 3 734,mark 4 440,
   mark 5 245,mark 6 175,mark 7 132,mark 8 6,
   pin 35 10 83,pin 40 8 97,pin 45 8 110,pin 50 8 123,
   pin 55 8 138,pin 60 8 151,pin 65 5 164,pin 70 5 127]
theorem band41 : FiniteCuts19227.Band 41 42 11000 11999 :=
  bands (h:=8800) rows41 [25,30,35,40,45,50,55,60,65,70]
    [11106,11236,11392,11574,11778,11999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows43 : List AnchorWindow.Row :=
  [mark 1 4401,mark 2 1467,mark 3 734,mark 4 440,
   mark 5 277,mark 6 198,mark 7 66,mark 8 40,
   mark 9 6,pin 40 10 97,pin 45 8 110,pin 50 8 123,
   pin 55 8 137,pin 60 8 151,pin 65 8 164,pin 70 5 99]
theorem band43 : FiniteCuts19227.Band 43 44 11000 11999 :=
  bands (h:=8800) rows43 [25,30,35,40,45,50,55,60,65,70]
    [11112,11253,11423,11625,11850,11999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.SourceWindow
