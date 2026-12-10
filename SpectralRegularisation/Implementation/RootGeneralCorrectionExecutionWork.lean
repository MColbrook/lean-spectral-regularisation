module

public import SpectralRegularisation.Implementation.RootGeneralCorrectionCoreWork

@[expose] public section

/-! Configure the complete correction arena and execute the seven product
and subtraction kernels. All original source and output-basis words below
the post-inverse frontier survive this final matrix construction. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralGenerator
open Matrix DeterministicSpectralRegularisation NLAFFTClientCauchyDenseCanonicalData
  NLAFFTClientStoredCandidatePrefix NLABalancedRecoveryStageSequence

def correctionProgram {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) :=
  sequenceProgram (NLANaturalIndexCode.program correctionLayoutCode) (correctionCore sch)
def correctionClock (q R : ℕ) (g : CorrLayout) := 15+correctionCoreClock q R g

theorem compute_correction {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q) {g : CorrLayout}
    (s : MachineState) (pc : s.pc=0) (inputs : CorrInputs g s) (live : CorrLive g) :
    let A:=rawMatrix s.memory g.oldX g.n g.n*rawMatrix s.memory g.qptr g.n g.r
    let L:=(rawMatrix s.memory g.sptr g.n g.v)ᴴ*rawMatrix s.memory g.oldW g.n g.n
    let H:=rawMatrix s.memory g.gen g.r g.n*rawMatrix s.memory g.wptr g.n g.n
    let F:=rawMatrix s.memory g.fptr g.r g.v
    ∃ t f,execute (correctionProgram sch) t s=some f ∧ Halted (correctionProgram sch) f ∧
      t ≤ correctionClock q R g ∧ CorrBook g f ∧ Prefix g.base s f ∧
      (∀ i,128066 ≤ i → f.indices i=s.indices i) ∧ (∀ i,32 ≤ i → f.registers i=s.registers i) ∧
      rawMatrix f.memory g.delta g.n g.n=A*(H-F*L) := by
  let b:=NLANaturalIndexCode.run correctionLayoutCode s
  let b0:={b with pc:=0}
  have book : CorrBook g b0:=(corr_layout s inputs).transfer (fun _ _=>rfl)
  have mem : b0.memory=s.memory:=NLANaturalIndexCode.run_memory _ _
  obtain ⟨u,d,hd,answer⟩:=corr_core sch hq b0 rfl book live
  obtain ⟨eb,hb,_⟩:=NLANaturalIndexCode.program_correct correctionLayoutCode s pc
  have ex:=execute_sequence (NLANaturalIndexCode.program correctionLayoutCode) (correctionCore sch)
    s b d 14 u eb hb hd.execution
  refine ⟨_,_,ex,halted_sequence _ _ _ hd.halted,?_,book.transfer hd.indices,?_,?_,?_,?_⟩
  · exact Nat.add_le_add_left hd.clock 15
  · intro x hx
    exact (hd.memory x hx).trans (congrFun mem x)
  · intro i hi
    exact (hd.indices i (by omega)).trans (corr_layout_frame s _ (Or.inr hi))
  · intro i hi
    exact (hd.reals i hi).trans (congrFun (NLANaturalIndexCode.run_reals correctionLayoutCode s) i)
  · simpa only [mem,relocateState] using answer

end NLARootGeneralGenerator
end
