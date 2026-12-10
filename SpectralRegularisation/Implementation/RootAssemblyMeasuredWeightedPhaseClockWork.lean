module

public import SpectralRegularisation.Implementation.RootAssemblyMeasuredPaddedOverheadWork

@[expose] public section
noncomputable section
namespace NLARootBatch.LocalTarget
open NLARootLocalStagePotential NLARootIndividualReference NLARootFirstIndividualPhase
def acceptedWeightedConstant:ℝ:=(NLAPhaseWeightRuntime.clockConstant 7+NLAPhaseMultipointRuntime.clockConstant 7+
    2*NLAPolynomialMultipointRuntime.clockConstant 7+500)*acceptedTransformConstant
theorem accepted_weighted_phase_clock (p:Parameters){Ab A:ℕ}(amp:(Ab:ℝ)≤2+128*(p.n:ℝ)*Real.sqrt ((paperM p.n p.depth:ℝ)*(p.L:ℝ)))
    (ad:A≤2*Ab):NLAFastComputedPhaseRuntime.costBound 7 Ab A (2*p.n+1) (p.n+1) (p.n+1) p.n p.n+10≤
      acceptedWeightedConstant*acceptedPhaseRate p:=by
  obtain ⟨pad,circle⟩:=round_transform_sizes p.n Ab A ad
  have hp:=(accepted_transform_charges p amp pad.1 pad.2).1
  have hc:=(accepted_transform_charges p amp circle.1 circle.2).2
  have one:1≤p.n+1+p.n+2:=by omega
  have ev:=(accepted_transform_charges p amp one (by unfold commonSize;omega)).2
  have eh:=mul_le_mul_of_nonneg_left ev (NLAPolynomialMultipointRuntime.clockConstant_positive 7).le
  have wh:=mul_le_mul_of_nonneg_left hp (NLAPhaseWeightRuntime.clockConstant_positive 7).le
  have ch:=mul_le_mul_of_nonneg_left hc (NLAPhaseMultipointRuntime.clockConstant_positive 7).le
  have oh:=accepted_padded_overhead p amp
  dsimp only [NLAFastComputedPhaseRuntime.costBound,NLAFastWeightedPhaseRuntime.costBound,acceptedWeightedConstant]
  nlinarith only [eh,wh,ch,oh]
end NLARootBatch.LocalTarget
end
