module

public import SpectralRegularisation.Implementation.RootGeneralInverseRecoveryProgramWork

@[expose] public section

/-! Charge the address calculations and recover both inverse identities
and the low-rank displacement of the matrix actually written by the
program. The original inputs and the persistent high-register cache survive. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralInverse
open Matrix DeterministicSpectralRegularisation NLARootGeneralAuxiliaryLayout NLARootGeneralAuxiliaryProduct
  NLAAuxiliaryCauchyNodes NLAStructuredCorrection NLARootGeneralCandidate NLAFFTClientCauchyDenseCanonicalData
  NLAFFTClientStoredCandidatePrefix NLABalancedRecoveryStageSequence

def readyRecovery {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  sequenceProgram (NLANaturalIndexCode.program recoveryCode) (recoveryProgram scheme)

theorem ready_recovery {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    {g : Layout} {anchor : ℕ} {l z : Fin g.n → ℂ} {Q : Matrix (Fin g.n) (Fin g.r) ℂ}
    {G : Matrix (Fin g.r) (Fin g.n) ℂ} (s : MachineState) (pc : s.pc=0)
    (book : Book g s) (addr : bank s 31=anchor) (live : NLARootGeneralAuxiliaryLayout.Live g)
    (ha : g.endPtr≤anchor) (words : Words g l z Q G s) (guards : Guards l z)
    (inverse : rawMatrix s.memory g.auxiliary g.n g.n*
      (cauchyArray (shiftedNodes 8) l*coordinates l z Q G*cauchyArray z (shiftedNodes 12))=1) :
    ∃ (t : ℕ) (f : MachineState), execute (readyRecovery scheme) t s=some f ∧ Halted (readyRecovery scheme) f ∧
      t ≤ 8+recoveryClock q R g.n anchor ∧ RecoveryBook g anchor f ∧ Prefix anchor s f ∧
      (∀ i : ℕ, 128044 ≤ i → f.indices i=s.indices i) ∧ (∀ i : ℕ, 32 ≤ i → f.registers i=s.registers i) ∧
      let V:=rawMatrix f.memory (coordinateInverseAddr g.n anchor) g.n g.n
      let Y:=coordinates l z Q G
      V*Y=1 ∧ Y*V=1 ∧ diagonal z*V-V*diagonal l=(V*Q)*(G*V) := by
  let a:=NLANaturalIndexCode.run recoveryCode s
  let a0:={a with pc:=0}
  have ea:=NLANaturalIndexCode.program_correct recoveryCode s pc
  have ba : RecoveryBook g anchor a0:=(recover_addresses s book anchor addr).transfer (fun _ _=>rfl)
  have eqm : a0.memory=s.memory:=NLANaturalIndexCode.run_memory _ _
  have aw : Words g l z Q G a0 := words.transfer live (fun x _=>congrFun eqm x)
  obtain ⟨u,b,h,actual⟩:=recover_program scheme hq a0 rfl ba live ha aw guards
  let f:=relocateState (NLANaturalIndexCode.program recoveryCode).length b
  have ex:=execute_sequence _ _ s a b 7 u ea.1 ea.2.1 h.execution
  have actualF : rawMatrix f.memory (coordinateInverseAddr g.n anchor) g.n g.n=
      cauchyArray z (shiftedNodes 12)*rawMatrix s.memory g.auxiliary g.n g.n*cauchyArray (shiftedNodes 8) l := by
    change rawMatrix b.memory (coordinateInverseAddr g.n anchor) g.n g.n=_
    rw [←eqm]
    exact actual
  obtain ⟨vi,iv⟩:=recover_coordinates _ _ _ _ inverse
  have disp:=inverse_generators l z Q G _ _ vi iv (coordinates_displacement l z Q G guards.apart)
  have bf : RecoveryBook g anchor f:=ba.transfer (fun i hi=>h.indices i hi)
  refine ⟨_,f,ex,halted_sequence _ _ _ h.halted,?_,bf,?_,?_,?_,?_⟩
  · have hu:=h.clock;omega
  · intro x hx
    exact (h.memory x hx).trans (congrFun eqm x)
  · intro i hi
    exact (h.indices i (by omega)).trans (recovery_frame s i (Or.inr hi))
  · intro i hi
    exact (h.reals i hi).trans (congrFun (NLANaturalIndexCode.run_reals recoveryCode s) i)
  · dsimp only
    rw [actualF]
    exact ⟨vi,iv,disp⟩

end NLARootGeneralInverse
end
