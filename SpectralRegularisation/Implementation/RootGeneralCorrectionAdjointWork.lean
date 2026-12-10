module

public import SpectralRegularisation.Implementation.RootGeneralCorrectionPortsWork
public import SpectralRegularisation.Implementation.RectangularTransposeRootWork
public import SpectralRegularisation.Implementation.RootInitialCandidateFramesWork

@[expose] public section

/-! Compute the ordinary complex adjoint of the original stored left factor. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralGenerator
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLARootGeneralAuxiliaryProduct
  NLAFFTClientCauchyDenseCanonicalData NLABalancedRecoveryStageSequence NLARootInitialCandidateFrames

def adjPorts : List (ℕ×ℕ) := [(1500,0),(1501,1002),(1502,1006),(1503,48)]
def adjProgram := portProgram adjPorts NLARectangularConjugateTranspose.transposeProgram

theorem corr_adjoint (s : MachineState) (pc : s.pc=0) :
    let n:=bank s 0
    let v:=bank s 1002
    let src:=bank s 1006
    let out:=bank s 48
    ∃ t f,Step adjProgram (6+80*(n+v+1)^2) out s f t ∧
      rawMatrix f.memory out v n=(rawMatrix s.memory src n v)ᴴ := by
  let b:={(run (portMoves adjPorts) s) with pc:=0}
  have low : ∀ p∈adjPorts,p.1<128000:=by decide
  have safe : NLANaturalIndexSSA.Safe (portMoves adjPorts):=by decide
  have cp:=port_read adjPorts low safe s
  have h : NLARectangularConjugateTranspose.Inputs (bank s 0) (bank s 1002) (bank s 1006) (bank s 48) b :=
    ⟨cp 1500 0 (by decide),cp 1501 1002 (by decide),cp 1502 1006 (by decide),cp 1503 48 (by decide)⟩
  obtain ⟨t,f,ex,hh,_,ct,adj,_,mem,idx,reg⟩:=NLARectangularTransposeRoot.transposeProgram_correct _ _ _ _ b rfl h
  have st : Step NLARectangularConjugateTranspose.transposeProgram (80*(bank s 0+bank s 1002+1)^2)
      (bank s 48) b f t := by
    refine ⟨ex,hh,ct,?_,fun i hi=>idx i (by omega),fun i hi=>reg i (by omega)⟩
    intro x hx
    apply mem x (Or.inl hx) (Or.inl _)
    dsimp only [NLARectangularConjugateTranspose.freshBase]
    omega
  have both:=charge_ports adjPorts low _ _ _ s pc t f st
  refine ⟨_,_,both,?_⟩
  have eqm : b.memory=s.memory:=run_memory _ _
  simpa only [raw_readRect,eqm,relocateState] using adj

end NLARootGeneralGenerator
end
