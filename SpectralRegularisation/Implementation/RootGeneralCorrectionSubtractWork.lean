module

public import SpectralRegularisation.Implementation.RootGeneralCorrectionPortsWork
public import SpectralRegularisation.Implementation.RealWordSubtractRectWork
public import SpectralRegularisation.Implementation.RootInitialCandidateFramesWork

@[expose] public section

/-! Subtract two freshly computed r by n factors as ordinary complex matrices. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralGenerator
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLARootGeneralAuxiliaryProduct
  NLAFFTClientCauchyDenseCanonicalData NLABalancedRecoveryStageSequence NLARootInitialCandidateFrames

def subPorts : List (ℕ×ℕ) := [(0,63),(15,50),(16,51),(17,52)]
def subProgram := portProgram subPorts NLARealWordSubtract.subtractProgram

theorem corr_subtract (s : MachineState) (pc : s.pc=0) {r n : ℕ}
    (count : bank s 63=2*r*n) (ls : bank s 50+2*r*n≤bank s 52) (rs : bank s 51+2*r*n≤bank s 52) :
    ∃ t f,Step subProgram (6+(18*r*n+7)) (bank s 52) s f t ∧
      rawMatrix f.memory (bank s 52) r n=rawMatrix s.memory (bank s 50) r n-rawMatrix s.memory (bank s 51) r n := by
  let b:={(run (portMoves subPorts) s) with pc:=0}
  have low : ∀ p∈subPorts,p.1<128000:=by decide
  have cp:=port_read subPorts low (by decide) s
  obtain ⟨t,f,ex,hh,_,ct,res,mem,_,idx,reg⟩:=NLARealWordSubtractRect.subtractProgram_rectangular_correct
    r n (bank s 50) (bank s 51) (bank s 52) b rfl ((cp 0 63 (by decide)).trans count)
    (cp 15 50 (by decide)) (cp 16 51 (by decide)) (cp 17 52 (by decide)) (Or.inr ls) (Or.inr rs)
  have st : Step NLARealWordSubtract.subtractProgram (18*r*n+7) (bank s 52) b f t :=
    ⟨ex,hh,ct,fun x hx=>mem x (Or.inl hx),fun i hi=>idx i (by omega),fun i hi=>reg i (by omega)⟩
  have both:=charge_ports subPorts low _ _ _ s pc t f st
  refine ⟨_,_,both,?_⟩
  have eqm : b.memory=s.memory:=run_memory _ _
  simpa only [raw_readRect,eqm,relocateState] using res

end NLARootGeneralGenerator
end
