module

public import SpectralRegularisation.Implementation.RootAssemblyMeasuredAcceptedTransformWork

@[expose] public section
noncomputable section
namespace NLARootBatch.LocalTarget
open NLARootLocalStagePotential NLARootIndividualReference NLARootFirstIndividualPhase
theorem accepted_padded_overhead (p:Parameters){Ab:ℕ}(amp:(Ab:ℝ)≤2+128*(p.n:ℝ)*Real.sqrt ((paperM p.n p.depth:ℝ)*(p.L:ℝ))):
   13*(Ab:ℝ)+10+30*((2*p.n+1:ℕ):ℝ)+((p.n*(11*Nat.clog 2 (2*p.n+1)+106)+8*(2*p.n):ℕ):ℝ)+157+10 ≤
    500*(acceptedTransformConstant*acceptedPhaseRate p):=by
  let v:=2*p.n+1
  let e:=NLAPolynomialClientRuntime.exponent 7
  let lg:=Nat.clog 2 v
  let R:=acceptedTransformConstant*acceptedPhaseRate p
  have he:1≤e:=by norm_num [e,NLAPolynomialClientRuntime.exponent]
  have lift (u:ℕ)(u1:1≤u): (u:ℝ)≤(u:ℝ)^e:=by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤u by exact_mod_cast u1) he
  have A:((1+Ab:ℕ):ℝ)≤R:=(lift (1+Ab) (by omega)).trans (accepted_transform_charges p amp (by omega : 1≤1+Ab) (by unfold commonSize;omega)).1
  have V1:1≤v:=by dsimp only [v];omega
  have vc:=accepted_transform_charges p amp V1 (by unfold v commonSize;omega)
  have VE:(v:ℝ)≤(v:ℝ)^e:=lift v V1
  have ne:(p.n:ℝ)≤(v:ℝ)^e:=(show (p.n:ℝ)≤v by exact_mod_cast (show p.n≤v by dsimp [v];omega)).trans VE
  have ve1:1≤(v:ℝ)^e:=(show (1:ℝ)≤v by exact_mod_cast V1).trans VE
  have vl:((lg:ℝ)+4)^2*(v:ℝ)^e≤R:=vc.2
  have small:(p.n:ℝ)*((11:ℝ)*lg+106)+8*(2*(p.n:ℝ))≤40*R:=by
    calc _ ≤ (v:ℝ)^e*((11:ℝ)*lg+106)+8*(2*(v:ℝ)^e):=by gcongr
         _ ≤ 40*(((lg:ℝ)+4)^2*(v:ℝ)^e):=by
           have pos:0≤(v:ℝ)^e:=Real.rpow_nonneg (by positivity) _
           nlinarith only [pos,mul_nonneg (Nat.cast_nonneg lg (α:=ℝ)) pos,mul_nonneg (sq_nonneg (lg:ℝ)) pos]
         _ ≤ 40*R:=by gcongr
  have V:(v:ℝ)≤R:=VE.trans vc.1
  have one:1≤R:=ve1.trans vc.1
  push_cast at A
  change _ ≤500*R
  change 13*(Ab:ℝ)+10+30*(v:ℝ)+((p.n*(11*lg+106)+8*(2*p.n):ℕ):ℝ)+157+10≤_
  push_cast
  linarith only [A,small,V,one]
end NLARootBatch.LocalTarget
end
