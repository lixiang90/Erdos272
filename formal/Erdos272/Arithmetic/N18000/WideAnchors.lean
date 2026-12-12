module

public import Erdos272.Certificates.N18000.AnchorCertificate

@[expose] public section
namespace JSP233.AnchorWindow
open Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows56 : List Row :=
  [mark 1 7500,mark 2 2500,mark 3 1250,mark 4 751,
   mark 5 500,mark 6 358,mark 7 268,mark 8 193,
   mark 9 154,mark 10 111,mark 11 93,mark 12 57,
   mark 13 49,pin 25 30 121,pin 30 30 24,pin 40 25 30,
   pin 45 15 51,pin 45 18 60,pin 50 15 123,pin 55 12 137,
   pin 60 12 151,pin 65 10 164,pin 70 8 145]
theorem band56 : FiniteCuts19227.Band 56 59 18000 18647 :=
  certify (h:=15000) rows56 [25,30,35,40,45,50,55,60,65,70]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows60 : List Row :=
  [mark 1 7501,mark 2 2500,mark 3 1250,mark 4 750,
   mark 5 500,mark 6 358,mark 7 268,mark 8 209,
   mark 9 167,mark 10 137,mark 11 114,mark 12 72,
   mark 13 62,mark 14 9,mark 15 31,pin 25 35 119,
   pin 30 35 31,pin 35 30 18,pin 40 25 6,pin 45 22 66,
   pin 50 15 123,pin 55 15 137,pin 60 12 152,pin 65 12 164]
theorem band60 : FiniteCuts19227.Band 60 64 18000 18647 :=
  certify (h:=15000) rows60 [25,30,35,40,45,50,55,60,65]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows65 : List Row :=
  [mark 1 7500,mark 2 2500,mark 3 1251,mark 4 750,
   mark 5 501,mark 6 358,mark 7 268,mark 8 209,
   mark 9 167,mark 10 137,mark 11 114,mark 12 89,
   mark 13 76,mark 15 40,mark 16 35,pin 25 35 143,
   pin 30 35 35,pin 35 35 33,pin 40 30 9,pin 45 25 27,
   pin 50 22 58,pin 55 15 137,pin 60 15 151,pin 65 12 98]
theorem band65 : FiniteCuts19227.Band 65 70 18000 18647 :=
  certify (h:=15000) rows65 [25,30,35,40,45,50,55,60,65]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows71 : List Row :=
  [mark 1 7501,mark 2 2501,mark 3 1250,mark 4 751,
   mark 5 337,mark 6 358,mark 7 268,mark 8 209,
   mark 9 167,mark 10 120,mark 11 114,mark 12 97,
   mark 13 83,mark 14 72,mark 16 56,mark 17 50,
   pin 25 35 168,pin 30 35 51,pin 35 35 40,pin 40 35 33,
   pin 45 30 8,pin 50 25 24,pin 55 22 75,pin 60 18 134]
theorem band71 : FiniteCuts19227.Band 71 76 18000 18647 :=
  certify (h:=15000) rows71 [25,30,35,40,45,50,55,60,65]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.AnchorWindow
