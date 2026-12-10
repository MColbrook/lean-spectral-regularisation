module

public import SpectralRegularisation.Implementation.RootGeneralCorrectionPortsWork
public import SpectralRegularisation.Implementation.UniformThinProductRootWork
public import SpectralRegularisation.Implementation.RootInitialCandidateFramesWork

@[expose] public section

/-! Multiply the n by r and r by n stored factors using the square thin
product, including the zero-width branch. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralGenerator
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLARootGeneralAuxiliaryProduct
  NLAFFTClientCauchyDenseCanonicalData NLABalancedRecoveryStageSequence NLARootInitialCandidateFrames

def finalThinPorts : List (ℕ×ℕ) := [(1600,0),(1601,1001),(1602,47),(1603,52),(1604,53)]
def finalThinProgram {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) :=
  portProgram finalThinPorts (NLAUniformThinProductProgram.thinProductProgram sch)

theorem corr_final_product {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    (s : MachineState) (pc : s.pc=0) :
    let n:=bank s 0
    let r:=bank s 1001
    ∃ t f, Step (finalThinProgram sch) (7+NLAUniformThinProductRoot.rootClock q R n r) (bank s 53) s f t ∧
      rawMatrix f.memory (bank s 53) n n=rawMatrix s.memory (bank s 47) n r*rawMatrix s.memory (bank s 52) r n := by
  let b:={(run (portMoves finalThinPorts) s) with pc:=0}
  have low : ∀ p∈finalThinPorts,p.1<128000:=by decide
  have cp:=port_read finalThinPorts low (by decide) s
  have ports : NLAUniformThinProductSetup.RawInputs (bank s 0) (bank s 1001) (bank s 47) (bank s 52) (bank s 53) b :=
    ⟨cp 1600 0 (by decide),cp 1601 1001 (by decide),cp 1602 47 (by decide),cp 1603 52 (by decide),cp 1604 53 (by decide)⟩
  obtain ⟨u,f,ex,hh,_,ct,res,_,mem,idx,reg⟩:=NLAUniformThinProductRoot.thinProductProgram_correct sch hq _ _ _ _ _ b rfl ports
  have st : Step (NLAUniformThinProductProgram.thinProductProgram sch) (NLAUniformThinProductRoot.rootClock q R
      (bank s 0) (bank s 1001)) (bank s 53) b f u := by
    refine ⟨ex,hh,ct,?_,fun i hi=>idx i (by omega),fun i hi=>reg i (by omega)⟩
    intro x hx
    apply mem x (Or.inl hx) (Or.inl _)
    dsimp only [NLAUniformThinProductSetup.freshBase]
    have h : bank s 53≤bank s 53+2*bank s 0*bank s 0 := by omega
    exact hx.trans_le (h.trans (le_max_right _ _))
  have both:=charge_ports finalThinPorts low _ _ _ s pc u f st
  refine ⟨_,_,both,?_⟩
  have eqm : b.memory=s.memory:=run_memory _ _
  rw [eqm] at res
  exact (raw_square _ _ _).trans res

end NLARootGeneralGenerator
end
