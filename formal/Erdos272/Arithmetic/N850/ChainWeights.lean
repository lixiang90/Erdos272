module

public import Erdos272.Retention.N850.ChainDensity

@[expose] public section
namespace JSP233.ChainWeights
open ChainDensity ChainSquare
set_option autoImplicit false
set_option maxHeartbeats 2200000

theorem start : Stage 11 (0/1000) (85758209/153679680) (867/100) (31769/100) := by
  refine .inr ⟨by decide,_,.inr (.inl ⟨rfl,rfl⟩),.inr ⟨by decide,25/1000,12/1000,
    (by simpa only [zero_div] using ReachExterior.third11_0),ReachExterior.third11_45,
    ⟨88/100,15430/1000,14606/1000,?_⟩,⟨93/100,16550/1000,15492/1000,?_⟩,⟨16775/1000,.inl ?_⟩,⟨18245/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,ChainSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem seven : Stage 11 (46/1000) (85758209/153679680) (867/100) (30384/100) := by
  refine .inr ⟨by decide,_,.inr (.inl ⟨rfl,rfl⟩),.inr ⟨by decide,25/1000,12/1000,
    (by simpa only [zero_div] using ReachExterior.third11_0),ReachExterior.third11_45,
    ⟨83/100,14720/1000,13885/1000,?_⟩,⟨91/100,15159/1000,14251/1000,?_⟩,⟨15722/1000,.inl ?_⟩,⟨17249/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,ChainSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem six : Stage 6 (0/1000) (61/144+1/25+1/36) (817/100) (26392/100) := by
  refine .inr ⟨by decide,_,.inr (.inr ⟨rfl,rfl⟩),.inr ⟨by decide,34/1000,22/1000,
    (by simpa only [zero_div] using ReachExterior.third6_0),(by convert ReachExterior.third6_70 using 1; norm_num),
    ⟨86/100,12989/1000,12050/1000,?_⟩,⟨90/100,13589/1000,12694/1000,?_⟩,⟨13287/1000,.inl ?_⟩,⟨14047/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,ChainSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem four : Stage 4 (0/1000) (61/144) (783/100) (22808/100) := by
  refine .inr ⟨by decide,_,.inl Dual1310Window.four,.inr ⟨by decide,56/1000,22/1000,
    (by simpa only [zero_div] using ReachExterior.third4_0),(by convert ReachExterior.third4_70 using 1; norm_num),
    ⟨83/100,10661/1000,9853/1000,?_⟩,⟨88/100,10600/1000,9653/1000,?_⟩,⟨12008/1000,.inl ?_⟩,⟨12895/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,ChainSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem three : Stage 3 (0/1000) (13/36) (775/100) (18654/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inr ⟨by decide,56/1000,22/1000,
    (by simpa only [zero_div] using ReachExterior.third3_0),(by convert ReachExterior.third3_120 using 1; norm_num),
    ⟨81/100,8818/1000,7950/1000,?_⟩,⟨85/100,8999/1000,8173/1000,?_⟩,⟨8905/1000,.inl ?_⟩,⟨9516/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,ChainSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem bridge : Stage 3 (0/1000) (13/36) (539/100) (17500/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inr ⟨by decide,56/1000,22/1000,
    (by simpa only [zero_div] using ReachExterior.third3_0),(by convert ReachExterior.third3_120 using 1; norm_num),
    ⟨81/100,8818/1000,7950/1000,?_⟩,⟨85/100,8999/1000,8173/1000,?_⟩,⟨8905/1000,.inl ?_⟩,⟨9516/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,ChainSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem two : Stage 2 (0/1000) (1/4) (539/100) (13892/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inl ⟨⟨79/100,7556/1000,6943/1000,?_⟩,⟨8038/1000,.inr ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,ChainSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem twice : Stage 2 (0/1000) (1/4) (333/100) (11430/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inl ⟨⟨78/100,7549/1000,7103/1000,?_⟩,⟨8164/1000,.inr ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,ChainSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem third : Stage 2 (0/1000) (1/4) (262/100) (10562/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inl ⟨⟨78/100,7581/1000,7137/1000,?_⟩,⟨8219/1000,.inr ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,ChainSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem last : Stage 2 (0/1000) (1/4) (241/100) (10300/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inl ⟨⟨78/100,7591/1000,7147/1000,?_⟩,⟨8237/1000,.inr ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,ChainSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem unit : Stage 1 (0/1000) (0) (234/100) (7958/100) := by
  refine .inl ⟨75/100,5278/1000,4907/1000,?_⟩
  all_goals norm_num [Split,Fits,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,ChainSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem finish : Stage 1 (0/1000) (0) (192/100) (7384/100) := by
  refine .inl ⟨75/100,5293/1000,4922/1000,?_⟩
  all_goals norm_num [Split,Fits,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,ChainSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

end JSP233.ChainWeights
