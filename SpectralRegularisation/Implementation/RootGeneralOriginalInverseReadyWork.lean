module

public import SpectralRegularisation.Implementation.RootGeneralOriginalInverseProductWork

@[expose] public section

/-! Execute the three address additions, the two thin products, and the
FFT evaluation of the original inverse. The retained pointer to W₀ is
read from the cache written by the original-source program. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralInverse
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
  NLARootGeneralAuxiliaryProduct NLARootGeneralAuxiliaryLayout NLAFFTClientCauchyDenseCanonicalData
  NLAFFTClientStoredCandidatePrefix

def readyW {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  sequenceProgram (NLANaturalIndexCode.program wLayoutCode) (originalWProgram scheme)

theorem ready_w {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    {g : Layout} {anchor oldW : ℕ} {l z : Fin g.n → ℂ} {Q : Matrix (Fin g.n) (Fin g.r) ℂ}
    {G : Matrix (Fin g.r) (Fin g.n) ℂ} (s : MachineState) (pc : s.pc=0)
    (b : RecoveryBook g anchor s) (addr : bank s 1009=oldW) (live : Live g) (ha : g.endPtr ≤ anchor)
    (old : oldW+2*g.n*g.n ≤ g.front) (words : Words g l z Q G s) (guards : Guards l z)
    (qword : rawMatrix s.memory g.qptr g.n g.r=Q) (V : CMatrix g.n)
    (vword : rawMatrix s.memory (coordinateInverseAddr g.n anchor) g.n g.n=V)
    (disp : diagonal z*V-V*diagonal l=(V*Q)*(G*V)) :
    ∃ (t : ℕ) (f : MachineState), execute (readyW scheme) t s=some f ∧ Halted (readyW scheme) f ∧
      t ≤ 4+originalWClock q R g anchor ∧ WBook g anchor oldW f ∧ Prefix (recoveryEnd g.n anchor) s f ∧
      (∀ i : ℕ, 128047 ≤ i → f.indices i=s.indices i) ∧ (∀ i : ℕ, 32 ≤ i → f.registers i=s.registers i) ∧
      rawMatrix f.memory (wAddr g anchor) g.n g.n=V*rawMatrix s.memory oldW g.n g.n := by
  let a:=NLANaturalIndexCode.run wLayoutCode s
  let a0:={a with pc:=0}
  have ba : WBook g anchor oldW a0:=(w_layout s b addr).transfer (fun _ _=>rfl)
  have ea:=NLANaturalIndexCode.program_correct wLayoutCode s pc
  have m : a0.memory=s.memory:=NLANaturalIndexCode.run_memory _ _
  have w : Words g l z Q G a0:=words.transfer live (fun i _=>congrFun m i)
  obtain ⟨u,e,h,actual⟩:=original_w scheme hq a0 rfl ba live ha old w guards (m.symm ▸ qword) V (m.symm ▸ vword) disp
  let f:=relocateState (NLANaturalIndexCode.program wLayoutCode).length e
  have ex:=execute_sequence _ _ s a e 3 u ea.1 ea.2.1 h.execution
  refine ⟨_,f,ex,halted_sequence _ _ _ h.halted,?_,ba.transfer h.indices,?_,?_,?_,?_⟩
  · have:=h.clock;omega
  · intro i hi
    exact (h.memory i hi).trans (congrFun m i)
  · intro i hi
    exact (h.indices i (by omega)).trans (w_layout_frame s i (Or.inr hi))
  · intro i hi
    exact (h.reals i hi).trans (congrFun (NLANaturalIndexCode.run_reals wLayoutCode s) i)
  · change rawMatrix e.memory _ _ _=_
    rw [←m]
    exact actual

end NLARootGeneralInverse
end
