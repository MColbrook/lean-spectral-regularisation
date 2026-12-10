module

public import SpectralRegularisation.Implementation.RootGeneralCorrectionPortsWork
public import SpectralRegularisation.Implementation.GeneralRectangularProductRootWork

@[expose] public section

/-! Multiply the original r by s matrix with the s by n factor. The
ordinary rectangular kernel costs O(nrs), within the cofactor budget. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralGenerator
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLARootGeneralAuxiliaryProduct
  NLAFFTClientCauchyDenseCanonicalData NLABalancedRecoveryStageSequence NLARootInitialCandidateFrames

def rectPorts : List (ℕ×ℕ) := [(47014,1001),(47000,1002),(47001,0),(47002,1005),(47003,49),(47004,51)]
def rectProgram := portProgram rectPorts NLAGeneralRectangularProductProgram.matrixProgram

theorem corr_rect (s : MachineState) (pc : s.pc=0)
    (ls : bank s 1005+2*bank s 1001*bank s 1002≤bank s 51)
    (rs : bank s 49+2*bank s 1002*bank s 0≤bank s 51) :
    let n:=bank s 0
    let r:=bank s 1001
    let v:=bank s 1002
    ∃ t f,Step rectProgram (8+NLAGeneralRectangularProductProgram.clock r n v) (bank s 51) s f t ∧
      rawMatrix f.memory (bank s 51) r n=rawMatrix s.memory (bank s 1005) r v*rawMatrix s.memory (bank s 49) v n := by
  let b:={(run (portMoves rectPorts) s) with pc:=0}
  have low : ∀ p∈rectPorts,p.1<128000:=by decide
  have cp:=port_read rectPorts low (by decide) s
  obtain ⟨f,ex,hh,_,_,_,_,_,_,res,mem,idx,reg⟩:=NLAGeneralRectangularProductRoot.matrixProgram_correct
    (bank s 1001) (bank s 0) (bank s 1002) (bank s 1005) (bank s 49) (bank s 51) b rfl
    (cp 47014 1001 (by decide)) (cp 47000 1002 (by decide)) (cp 47001 0 (by decide))
    (cp 47002 1005 (by decide)) (cp 47003 49 (by decide)) (cp 47004 51 (by decide)) ls rs
  let c:=NLAGeneralRectangularProductProgram.clock (bank s 1001) (bank s 0) (bank s 1002)
  have st : Step NLAGeneralRectangularProductProgram.matrixProgram c (bank s 51) b f c :=
    ⟨ex,hh,le_rfl,fun x hx=>mem x (Or.inl hx),fun i hi=>idx i (by omega),fun i hi=>reg i (by omega)⟩
  have both:=charge_ports rectPorts low _ _ _ s pc c f st
  refine ⟨_,_,both,?_⟩
  have eqm : b.memory=s.memory:=run_memory _ _
  apply Matrix.ext
  intro i j
  have one:=res i.val i.isLt j.val j.isLt
  rw [NLAGeneralRectangularProductWords.entryValue,←Fin.sum_univ_eq_sum_range] at one
  simpa only [rawMatrix,Matrix.mul_apply,relocateState,eqm] using one

end NLARootGeneralGenerator
end
