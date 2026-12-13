module

public import Erdos272.Retention.N800.TransferDensity

@[expose] public section
namespace JSP233.TransferWeights
open TransferDensity TransferSquare
set_option autoImplicit false
set_option maxHeartbeats 2200000

theorem start : Stage 11 (0/1000) (85758209/153679680) (867/100) (29804/100) := by
  refine .inr ⟨by decide,_,.inr (.inl ⟨rfl,rfl⟩),.inr ⟨by decide,25/1000,12/1000,
    (by simpa only [zero_div] using ReachExterior.third11_0),ReachExterior.third11_45,
    ⟨89/100,14951/1000,13910/1000,?_⟩,⟨93/100,15945/1000,14952/1000,?_⟩,⟨16185/1000,.inl ?_⟩,⟨17626/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,TransferSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem seven : Stage 11 (46/1000) (85758209/153679680) (867/100) (28544/100) := by
  refine .inr ⟨by decide,_,.inr (.inl ⟨rfl,rfl⟩),.inr ⟨by decide,25/1000,12/1000,
    (by simpa only [zero_div] using ReachExterior.third11_0),ReachExterior.third11_45,
    ⟨84/100,14146/1000,13215/1000,?_⟩,⟨91/100,14695/1000,13756/1000,?_⟩,⟨15169/1000,.inl ?_⟩,⟨16664/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,TransferSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem six : Stage 6 (0/1000) (61/144+1/25+1/36) (817/100) (24784/100) := by
  refine .inr ⟨by decide,_,.inr (.inr ⟨rfl,rfl⟩),.inr ⟨by decide,34/1000,22/1000,
    (by simpa only [zero_div] using ReachExterior.third6_0),(by convert ReachExterior.third6_70 using 1; norm_num),
    ⟨86/100,12495/1000,11615/1000,?_⟩,⟨90/100,13108/1000,12268/1000,?_⟩,⟨12845/1000,.inl ?_⟩,⟨13603/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,TransferSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem four : Stage 4 (0/1000) (61/144) (783/100) (21497/100) := by
  refine .inr ⟨by decide,_,.inl Dual1310Window.four,.inr ⟨by decide,56/1000,22/1000,
    (by simpa only [zero_div] using ReachExterior.third4_0),(by convert ReachExterior.third4_70 using 1; norm_num),
    ⟨84/100,10363/1000,9383/1000,?_⟩,⟨88/100,10247/1000,9353/1000,?_⟩,⟨11607/1000,.inl ?_⟩,⟨12485/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,TransferSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem three : Stage 3 (0/1000) (13/36) (775/100) (17694/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inr ⟨by decide,56/1000,22/1000,
    (by simpa only [zero_div] using ReachExterior.third3_0),(by convert ReachExterior.third3_120 using 1; norm_num),
    ⟨81/100,8504/1000,7687/1000,?_⟩,⟨86/100,8777/1000,7818/1000,?_⟩,⟨8598/1000,.inl ?_⟩,⟨9237/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,TransferSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem bridge : Stage 3 (0/1000) (13/36) (551/100) (15412/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inr ⟨by decide,56/1000,22/1000,
    (by simpa only [zero_div] using ReachExterior.third3_0),(by convert ReachExterior.third3_120 using 1; norm_num),
    ⟨81/100,8557/1000,7746/1000,?_⟩,⟨85/100,8776/1000,8002/1000,?_⟩,⟨8656/1000,.inl ?_⟩,⟨9321/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,TransferSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem two : Stage 2 (0/1000) (1/4) (452/100) (12318/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inl ⟨⟨80/100,7385/1000,6650/1000,?_⟩,⟨7807/1000,.inr ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,TransferSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem twice : Stage 2 (0/1000) (1/4) (315/100) (10504/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inl ⟨⟨79/100,7336/1000,6771/1000,?_⟩,⟨7874/1000,.inr ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,TransferSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem third : Stage 2 (0/1000) (1/4) (256/100) (9858/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inl ⟨⟨79/100,7354/1000,6792/1000,?_⟩,⟨7910/1000,.inr ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,TransferSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem last : Stage 2 (0/1000) (1/4) (240/100) (9666/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inl ⟨⟨78/100,7278/1000,6873/1000,?_⟩,⟨7920/1000,.inr ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,TransferSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem unit : Stage 1 (0/1000) (0) (235/100) (7408/100) := by
  refine .inl ⟨76/100,5166/1000,4718/1000,?_⟩
  all_goals norm_num [Split,Fits,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,TransferSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem finish : Stage 1 (0/1000) (0) (188/100) (6924/100) := by
  refine .inl ⟨75/100,5089/1000,4749/1000,?_⟩
  all_goals norm_num [Split,Fits,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,TransferSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

end JSP233.TransferWeights
