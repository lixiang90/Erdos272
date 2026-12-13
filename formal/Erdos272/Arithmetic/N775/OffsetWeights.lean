module

public import Erdos272.Retention.N775.OffsetDensity

@[expose] public section
namespace JSP233.OffsetWeights
open OffsetDensity OffsetSquare
set_option autoImplicit false
set_option maxHeartbeats 2200000

theorem start : Stage 11 (0/1000) (85758209/153679680) (870/100) (29149/100) := by
  refine .inr ⟨by decide,_,.inr (.inl ⟨rfl,rfl⟩),.inr ⟨by decide,25/1000,12/1000,
    (by simpa only [zero_div] using ReachExterior.third11_0),ReachExterior.third11_45,
    ⟨88/100,14711/1000,14141/1000,?_⟩,⟨93/100,16055/1000,15052/1000,?_⟩,⟨16291/1000,.inl ?_⟩,⟨17720/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,OffsetSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem seven : Stage 11 (46/1000) (85758209/153679680) (870/100) (27936/100) := by
  refine .inr ⟨by decide,_,.inr (.inl ⟨rfl,rfl⟩),.inr ⟨by decide,25/1000,12/1000,
    (by simpa only [zero_div] using ReachExterior.third11_0),ReachExterior.third11_45,
    ⟨82/100,14161/1000,13543/1000,?_⟩,⟨90/100,14448/1000,13952/1000,?_⟩,⟨15275/1000,.inl ?_⟩,⟨16757/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,OffsetSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem six : Stage 6 (0/1000) (61/144+1/25+1/36) (820/100) (24085/100) := by
  refine .inr ⟨by decide,_,.inr (.inr ⟨rfl,rfl⟩),.inr ⟨by decide,34/1000,22/1000,
    (by simpa only [zero_div] using ReachExterior.third6_0),(by convert ReachExterior.third6_70 using 1; norm_num),
    ⟨86/100,12521/1000,11653/1000,?_⟩,⟨91/100,13293/1000,12211/1000,?_⟩,⟨12915/1000,.inl ?_⟩,⟨13653/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,OffsetSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem four : Stage 4 (0/1000) (61/144) (786/100) (20972/100) := by
  refine .inr ⟨by decide,_,.inl Dual1310Window.four,.inr ⟨by decide,56/1000,22/1000,
    (by simpa only [zero_div] using ReachExterior.third4_0),(by convert ReachExterior.third4_70 using 1; norm_num),
    ⟨84/100,10374/1000,9387/1000,?_⟩,⟨88/100,10097/1000,9342/1000,?_⟩,⟨11675/1000,.inl ?_⟩,⟨12533/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,OffsetSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem three : Stage 3 (0/1000) (13/36) (778/100) (17274/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inr ⟨by decide,56/1000,22/1000,
    (by simpa only [zero_div] using ReachExterior.third3_0),(by convert ReachExterior.third3_120 using 1; norm_num),
    ⟨81/100,8446/1000,7656/1000,?_⟩,⟨86/100,8645/1000,7786/1000,?_⟩,⟨8609/1000,.inl ?_⟩,⟨9250/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,OffsetSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem bridge : Stage 3 (0/1000) (13/36) (565/100) (15034/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inr ⟨by decide,56/1000,22/1000,
    (by simpa only [zero_div] using ReachExterior.third3_0),(by convert ReachExterior.third3_120 using 1; norm_num),
    ⟨80/100,8480/1000,7807/1000,?_⟩,⟨85/100,8644/1000,7931/1000,?_⟩,⟨8665/1000,.inl ?_⟩,⟨9307/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,OffsetSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem two : Stage 2 (0/1000) (1/4) (452/100) (11822/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inl ⟨⟨80/100,7299/1000,6560/1000,?_⟩,⟨7786/1000,.inr ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,OffsetSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem twice : Stage 2 (0/1000) (1/4) (315/100) (10057/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inl ⟨⟨79/100,7222/1000,6655/1000,?_⟩,⟨7830/1000,.inr ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,OffsetSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem third : Stage 2 (0/1000) (1/4) (256/100) (9418/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inl ⟨⟨79/100,7229/1000,6665/1000,?_⟩,⟨7853/1000,.inr ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,OffsetSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem last : Stage 2 (0/1000) (1/4) (240/100) (9236/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inl ⟨⟨79/100,7231/1000,6668/1000,?_⟩,⟨7860/1000,.inr ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,OffsetSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem unit : Stage 1 (0/1000) (0) (235/100) (7048/100) := by
  refine .inl ⟨76/100,5018/1000,4571/1000,?_⟩
  all_goals norm_num [Split,Fits,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,OffsetSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem finish : Stage 1 (0/1000) (0) (188/100) (6582/100) := by
  refine .inl ⟨75/100,4932/1000,4594/1000,?_⟩
  all_goals norm_num [Split,Fits,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,OffsetSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

end JSP233.OffsetWeights
