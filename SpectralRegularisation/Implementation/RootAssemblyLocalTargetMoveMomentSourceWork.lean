module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetMeasuredFrameWork
public import SpectralRegularisation.Implementation.RootBatchEmbedTrueMomentSourceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.LocalTarget
open Matrix DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors NLARootBatch.Gather
 NLAResolventVectorAccuracy NLARootBatch.MomentEmbed NLALocalIterationMixedMomentExecutionData
theorem moment_source_same_storage {n r l m:ℕ}{D:SourceData n r l}{z:Fin n→ℂ}{pick:Selected D z}
    {a f:MachineState}(src:RealMomentSource D z pick m a)(words:f.memory=a.memory)(addr:f.indices=a.indices)
    (reals:f.registers=a.registers):RealMomentSource D z pick m f:=by
  rcases a with ⟨pa,ra,ia,ma⟩
  rcases f with ⟨pf,rf,ifinal,mf⟩
  dsimp only at words addr reals
  subst rf;subst ifinal;subst mf
  rcases src with ⟨s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12⟩
  exact ⟨s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12⟩
end NLARootBatch.LocalTarget
end
