module

public import Erdos272.Certificates.N7000.TripleBands

@[expose] public section
namespace JSP233.TripleWindow
open TripleWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows29 : List Row :=
  [mark 225 1 2825,mark 90 2 307,mark 100 2 514,mark 225 2 107,
   mark 75 3 93,mark 80 3 211,mark 90 3 155,mark 70 4 13,
   mark 75 4 104,pin 30 6 28,pin 30 9 34,pin 35 5 89,
   pin 40 5 102,pin 45 5 116,pin 50 4 129,pin 55 4 143,
   pin 60 4 156,pin 65 4 170,pin 70 4 171]
theorem band29 : FiniteCuts19227.Band 29 29 7000 7499 :=
  bands (h:=5650) rows29 [20,22,23,24,25,26,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [7020,7047,7076,7110,7152,7204,7261,7326,7398,7476,7499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows30 : List Row :=
  [mark 225 1 2825,mark 90 2 321,mark 100 2 514,mark 225 2 107,
   mark 75 3 106,mark 80 3 211,mark 90 3 141,mark 70 4 109,
   mark 75 4 91,mark 70 5 47,pin 30 6 9,pin 30 9 53,
   pin 35 6 89,pin 40 5 102,pin 45 5 116,pin 50 5 129,
   pin 55 5 143,pin 60 4 156,pin 65 4 170,pin 70 4 29]
theorem band30 : FiniteCuts19227.Band 30 30 7000 7499 :=
  bands (h:=5650) rows30 [20,22,23,24,25,26,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [7012,7028,7047,7072,7100,7137,7178,7224,7277,7335,7400,7476,7499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows31 : List Row :=
  [mark 225 1 2825,mark 90 2 321,mark 100 2 514,mark 225 2 107,
   mark 75 3 106,mark 80 3 211,mark 90 3 141,mark 70 4 151,
   mark 75 4 91,mark 65 5 35,mark 70 5 33,pin 30 7 22,
   pin 30 8 19,pin 30 9 6,pin 35 6 89,pin 40 6 102,
   pin 45 5 116,pin 50 5 129,pin 55 5 143,pin 60 5 156,
   pin 65 4 136]
theorem band31 : FiniteCuts19227.Band 31 31 7000 7499 :=
  bands (h:=5650) rows31 [20,23,24,25,26,27,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [7020,7047,7079,7116,7160,7209,7266,7332,7408,7488,7499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows32 : List Row :=
  [mark 225 1 2825,mark 90 2 321,mark 100 2 514,mark 225 2 107,
   mark 75 3 111,mark 80 3 211,mark 90 3 141,mark 70 4 183,
   mark 75 4 86,mark 65 5 116,pin 30 8 38,pin 35 6 15,
   pin 35 7 74,pin 40 6 102,pin 45 6 116,pin 50 6 129,
   pin 55 5 143,pin 60 5 156,pin 65 5 55]
theorem band32 : FiniteCuts19227.Band 32 32 7000 7499 :=
  bands (h:=5650) rows32 [20,24,25,26,27,28,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [7020,7041,7067,7100,7137,7180,7230,7290,7356,7430,7499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.TripleWindow
