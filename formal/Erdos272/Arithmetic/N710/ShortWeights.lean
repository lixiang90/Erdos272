module

public import Erdos272.Retention.N710.ShortDensity

@[expose] public section
namespace JSP233.ShortWeights
open ShortDensity ShortSquare
open GapCoreSquare (X Y V edge rate slope cost border fixed Endpoint OK)
set_option autoImplicit false
set_option maxHeartbeats 2200000

theorem start : Stage 6 (61/144+1/25+1/36) (1029/100) (27454/100) := by
  refine .inr ⟨by decide,_,.inr (.inr ⟨rfl,rfl⟩),.inr ⟨by decide,34/1000,22/1000,
    (by simpa only [zero_div] using ReachExterior.third6_0),(by convert ReachExterior.third6_70 using 1; norm_num),
    ⟨86/100,12659/1000,11683/1000,?_⟩,⟨91/100,13412/1000,12234/1000,?_⟩,⟨12806/1000,.inl ?_⟩,⟨13603/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,FlankDivisor.gain,X,Y,V,cost,GapCoreSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem six : Stage 6 (61/144+1/25+1/36) (842/100) (24367/100) := by
  refine .inr ⟨by decide,_,.inr (.inr ⟨rfl,rfl⟩),.inr ⟨by decide,34/1000,22/1000,
    (by simpa only [zero_div] using ReachExterior.third6_0),(by convert ReachExterior.third6_70 using 1; norm_num),
    ⟨86/100,12678/1000,11713/1000,?_⟩,⟨90/100,13300/1000,12363/1000,?_⟩,⟨12806/1000,.inl ?_⟩,⟨13662/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,FlankDivisor.gain,X,Y,V,cost,GapCoreSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem four : Stage 4 (61/144) (859/100) (21250/100) := by
  refine .inr ⟨by decide,_,.inl Dual1310Window.four,.inr ⟨by decide,56/1000,22/1000,
    (by simpa only [zero_div] using ReachExterior.third4_0),(by convert ReachExterior.third4_70 using 1; norm_num),
    ⟨84/100,10397/1000,9342/1000,?_⟩,⟨88/100,10169/1000,9294/1000,?_⟩,⟨11549/1000,.inl ?_⟩,⟨12408/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,FlankDivisor.gain,X,Y,V,cost,GapCoreSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem three : Stage 3 (13/36) (836/100) (17490/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inr ⟨by decide,56/1000,22/1000,
    (by simpa only [zero_div] using ReachExterior.third3_0),(by convert ReachExterior.third3_120 using 1; norm_num),
    ⟨81/100,8419/1000,7602/1000,?_⟩,⟨86/100,8721/1000,7739/1000,?_⟩,⟨8607/1000,.inl ?_⟩,⟨9140/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,FlankDivisor.gain,X,Y,V,cost,GapCoreSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem bridge : Stage 2 (1/4) (769/100) (14972/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inl ⟨⟨80/100,7289/1000,6483/1000,?_⟩,⟨7558/1000,.inr ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,FlankDivisor.gain,X,Y,V,cost,GapCoreSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem two : Stage 2 (1/4) (506/100) (12052/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inl ⟨⟨80/100,7300/1000,6504/1000,?_⟩,⟨7620/1000,.inr ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,FlankDivisor.gain,X,Y,V,cost,GapCoreSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem twice : Stage 2 (1/4) (354/100) (10260/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inl ⟨⟨79/100,7208/1000,6587/1000,?_⟩,⟨7669/1000,.inr ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,FlankDivisor.gain,X,Y,V,cost,GapCoreSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem unit : Stage 1 (0) (379/100) (8268/100) := by
  refine .inl ⟨77/100,5105/1000,4503/1000,?_⟩
  all_goals norm_num [Split,Fits,border,fixed,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,FlankDivisor.gain,X,Y,V,cost,GapCoreSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem third : Stage 1 (0) (229/100) (6740/100) := by
  refine .inl ⟨75/100,4911/1000,4538/1000,?_⟩
  all_goals norm_num [Split,Fits,border,fixed,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,FlankDivisor.gain,X,Y,V,cost,GapCoreSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem extra : Stage 1 (0) (189/100) (6255/100) := by
  refine .inl ⟨75/100,4911/1000,4541/1000,?_⟩
  all_goals norm_num [Split,Fits,border,fixed,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,FlankDivisor.gain,X,Y,V,cost,GapCoreSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem last : Stage 1 (0) (176/100) (6118/100) := by
  refine .inl ⟨75/100,4911/1000,4542/1000,?_⟩
  all_goals norm_num [Split,Fits,border,fixed,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,FlankDivisor.gain,X,Y,V,cost,GapCoreSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem finish : Stage 1 (0) (173/100) (6089/100) := by
  refine .inl ⟨75/100,4911/1000,4542/1000,?_⟩
  all_goals norm_num [Split,Fits,border,fixed,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,FlankDivisor.gain,X,Y,V,cost,GapCoreSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

end JSP233.ShortWeights
