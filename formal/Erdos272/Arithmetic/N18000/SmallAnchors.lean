module

public import Erdos272.Certificates.N18000.AnchorCertificate

@[expose] public section
namespace JSP233.AnchorWindow
open Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows41 : List Row :=
  [mark 1 7500,mark 2 2501,mark 3 1192,mark 4 716,
   mark 5 375,mark 6 268,mark 7 201,mark 8 87,
   mark 9 65,pin 25 18 42,pin 30 15 20,pin 35 15 83,
   pin 40 15 97,pin 45 12 111,pin 50 10 124,pin 55 8 137,
   pin 60 8 151,pin 65 8 164,pin 70 8 177,pin 75 5 191,
   pin 80 5 204,pin 85 5 218,pin 90 3 232]
theorem band41 : FiniteCuts19227.Band 41 43 18000 18647 :=
  certify (h:=15000) rows41 [25,30,35,40,45,50,55,60,65,70,75,80,85,90]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows44 : List Row :=
  [mark 1 7501,mark 2 2500,mark 3 1250,mark 4 750,
   mark 5 463,mark 6 331,mark 7 248,mark 8 134,
   mark 9 108,mark 10 51,pin 25 18 54,pin 35 18 83,
   pin 40 18 98,pin 45 12 110,pin 50 10 124,pin 55 10 137,
   pin 60 10 151,pin 65 8 165,pin 70 8 177,pin 75 8 191,
   pin 80 5 204,pin 85 5 19]
theorem band44 : FiniteCuts19227.Band 44 47 18000 18647 :=
  certify (h:=15000) rows44 [25,30,35,40,45,50,55,60,65,70,75,80,85]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows48 : List Row :=
  [mark 1 7500,mark 2 2501,mark 3 1250,mark 4 750,
   mark 5 500,mark 6 358,mark 7 268,mark 8 168,
   mark 9 134,mark 10 71,mark 11 59,pin 25 22 95,
   pin 35 22 53,pin 40 15 98,pin 45 12 110,pin 50 12 124,
   pin 55 10 119,pin 55 12 19,pin 60 10 151,pin 65 10 164,
   pin 70 8 177,pin 75 8 191]
theorem band48 : FiniteCuts19227.Band 48 51 18000 18647 :=
  certify (h:=15000) rows48 [25,30,35,40,45,50,55,60,65,70,75]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows52 : List Row :=
  [mark 1 7501,mark 2 2500,mark 3 1251,mark 4 750,
   mark 5 500,mark 6 358,mark 7 268,mark 8 189,
   mark 9 151,mark 10 109,mark 11 91,mark 12 45,
   mark 13 38,pin 25 25 126,pin 35 25 7,pin 40 18 15,
   pin 40 22 83,pin 45 15 111,pin 50 12 123,pin 55 12 137,
   pin 60 12 152,pin 65 10 164,pin 70 8 178]
theorem band52 : FiniteCuts19227.Band 52 55 18000 18647 :=
  certify (h:=15000) rows52 [25,30,35,40,45,50,55,60,65,70]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.AnchorWindow
