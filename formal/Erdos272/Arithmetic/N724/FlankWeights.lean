module

public import Erdos272.Retention.N724.FlankDensity

@[expose] public section
namespace JSP233.FlankWeights
open FlankDensity FlankSquare
set_option autoImplicit false
set_option maxHeartbeats 2200000

theorem start : Stage 11 (65/1000) (85758209/153679680) (795/100) (27276/100) := by
  refine .inr ⟨by decide,_,.inr (.inl ⟨rfl,rfl⟩),.inr ⟨by decide,25/1000,12/1000,
    (by simpa only [zero_div] using ReachExterior.third11_0),ReachExterior.third11_45,
    ⟨83/100,13870/1000,13080/1000,?_⟩,⟨91/100,14510/1000,13569/1000,?_⟩,⟨14793/1000,.inl ?_⟩,⟨16653/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,excess,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,FlankDivisor.gain,X,Y,V,cost,FlankSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem seven : Stage 11 (66/1000) (85758209/153679680) (795/100) (26269/100) := by
  refine .inr ⟨by decide,_,.inr (.inl ⟨rfl,rfl⟩),.inr ⟨by decide,25/1000,12/1000,
    (by simpa only [zero_div] using ReachExterior.third11_0),ReachExterior.third11_45,
    ⟨81/100,13861/1000,13332/1000,?_⟩,⟨89/100,14164/1000,13770/1000,?_⟩,⟨14762/1000,.inl ?_⟩,⟨16632/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,excess,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,FlankDivisor.gain,X,Y,V,cost,FlankSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem six : Stage 6 (67/1000) (61/144+1/25+1/36) (795/100) (22472/100) := by
  refine .inr ⟨by decide,_,.inr (.inr ⟨rfl,rfl⟩),.inr ⟨by decide,34/1000,22/1000,
    (by simpa only [zero_div] using ReachExterior.third6_0),(by convert ReachExterior.third6_70 using 1; norm_num),
    ⟨81/100,11170/1000,10437/1000,?_⟩,⟨88/100,11618/1000,10747/1000,?_⟩,⟨11760/1000,.inl ?_⟩,⟨12507/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,excess,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,FlankDivisor.gain,X,Y,V,cost,FlankSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem four : Stage 4 (0/1000) (61/144) (795/100) (20074/100) := by
  refine .inr ⟨by decide,_,.inl Dual1310Window.four,.inr ⟨by decide,56/1000,22/1000,
    (by simpa only [zero_div] using ReachExterior.third4_0),(by convert ReachExterior.third4_70 using 1; norm_num),
    ⟨83/100,10260/1000,9455/1000,?_⟩,⟨88/100,10166/1000,9300/1000,?_⟩,⟨11555/1000,.inl ?_⟩,⟨12418/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,excess,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,FlankDivisor.gain,X,Y,V,cost,FlankSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem three : Stage 3 (0/1000) (13/36) (795/100) (16922/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inr ⟨by decide,56/1000,22/1000,
    (by simpa only [zero_div] using ReachExterior.third3_0),(by convert ReachExterior.third3_120 using 1; norm_num),
    ⟨81/100,8418/1000,7602/1000,?_⟩,⟨86/100,8719/1000,7740/1000,?_⟩,⟨8610/1000,.inl ?_⟩,⟨9141/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,excess,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,FlankDivisor.gain,X,Y,V,cost,FlankSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem bridge : Stage 3 (0/1000) (13/36) (614/100) (14694/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inr ⟨by decide,56/1000,22/1000,
    (by simpa only [zero_div] using ReachExterior.third3_0),(by convert ReachExterior.third3_120 using 1; norm_num),
    ⟨81/100,8418/1000,7622/1000,?_⟩,⟨85/100,8601/1000,7861/1000,?_⟩,⟨8657/1000,.inl ?_⟩,⟨9179/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,excess,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,FlankDivisor.gain,X,Y,V,cost,FlankSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem two : Stage 2 (0/1000) (1/4) (457/100) (11326/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inl ⟨⟨79/100,7200/1000,6573/1000,?_⟩,⟨7629/1000,.inr ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,excess,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,FlankDivisor.gain,X,Y,V,cost,FlankSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem twice : Stage 2 (0/1000) (1/4) (311/100) (9727/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inl ⟨⟨79/100,7208/1000,6589/1000,?_⟩,⟨7680/1000,.inr ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,excess,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,FlankDivisor.gain,X,Y,V,cost,FlankSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem third : Stage 2 (0/1000) (1/4) (261/100) (9119/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inl ⟨⟨78/100,7118/1000,6660/1000,?_⟩,⟨7701/1000,.inr ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,excess,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,FlankDivisor.gain,X,Y,V,cost,FlankSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem extra : Stage 2 (0/1000) (1/4) (242/100) (8862/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inl ⟨⟨78/100,7120/1000,6663/1000,?_⟩,⟨7710/1000,.inr ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,excess,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,FlankDivisor.gain,X,Y,V,cost,FlankSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem last : Stage 2 (0/1000) (1/4) (234/100) (8762/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inl ⟨⟨78/100,7120/1000,6664/1000,?_⟩,⟨7713/1000,.inr ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,excess,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,FlankDivisor.gain,X,Y,V,cost,FlankSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem unit : Stage 1 (0/1000) (0) (231/100) (6676/100) := by
  refine .inl ⟨75/100,4910/1000,4537/1000,?_⟩
  all_goals norm_num [Split,Fits,border,fixed,excess,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,FlankDivisor.gain,X,Y,V,cost,FlankSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem finish : Stage 1 (0/1000) (0) (183/100) (6200/100) := by
  refine .inl ⟨75/100,4910/1000,4540/1000,?_⟩
  all_goals norm_num [Split,Fits,border,fixed,excess,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,FlankDivisor.gain,X,Y,V,cost,FlankSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

end JSP233.FlankWeights
