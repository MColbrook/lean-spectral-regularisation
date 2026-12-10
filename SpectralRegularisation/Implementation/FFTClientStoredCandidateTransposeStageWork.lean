module

/- Attributed actual stored-vector consumer port of StoredCandidateTransposeStageWork;
original strict source SHA256
5767ae8ac825034f526285fa030474a53b9936f3b64e3ec624423e33154f757c. Actual Cauchy calls use
the proved fixed32-capable quotient-FFT backend; internal K is explicit>=32. All runtime
n/r/s, source spans, node injectivities/Away, physical values and original prefix-only
memory/REAL41/Nat58500 frames are retained. Returned scratchStart is not an above-scratch
end bound. -/
public import SpectralRegularisation.Implementation.FFTClientStoredCandidateArgumentsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientStoredCandidateTransposeStage
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientStoredCandidateProgram NLAFFTClientStoredCandidateCalls NLAFFTClientStoredCandidateMetadata
variable {q R : ℕ}

structure Output (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (next rows cols source output ticks : ℕ) (initial final : MachineState) : Prop where
  execution : execute (candidateProgram K scheme) ticks initial=some final
  pc : final.pc=address K scheme next
  clock : ticks ≤ NLAOrdinaryRectangularTransposeProgram.transposeClock rows cols+1
  words : ∀i : Fin rows,∀j : Fin cols,
    readComplex final.memory output (j.val*rows+i.val)=readComplex initial.memory source (i.val*cols+j.val)
  memory : ∀x,(x<output ∨ output+2*rows*cols ≤ x) → final.memory x=initial.memory x
  indices : ∀i,3260 ≤ i → final.indices i=initial.indices i
  reals : ∀i,1 ≤ i → final.registers i=initial.registers i

theorem transpose_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (b next rows cols source output : ℕ) (hb : b<14)
    (hBlock : block K scheme b=call K scheme b next NLAOrdinaryRectangularTransposeProgram.transposeProgram)
    (s : MachineState) (hp : s.pc=address K scheme b)
    (hInput : NLAOrdinaryRectangularTransposeData.Inputs rows cols source output s)
    (hSeparate : NLAOrdinaryRectangularTransposeData.Separated rows cols source output) :
    ∃ticks final,Output K scheme next rows cols source output ticks s final := by
  let start : MachineState:={s with pc:=0}
  have hStartInput : NLAOrdinaryRectangularTransposeData.Inputs rows cols source output start :=
    ⟨hInput.rowCount,hInput.columnCount,hInput.sourceBase,hInput.outputBase⟩
  obtain ⟨ticks,result,he,hh,hpc,hc,h0,h1,h16,h17,hw,hm,hi,hr⟩:=
    NLAOrdinaryRectangularTransposeExecution.transposeProgram_correct rows cols source output
      hSeparate start rfl hStartInput
  let final:=callResult K scheme b next result
  have heCall : execute (candidateProgram K scheme) (ticks+1) s=some final :=
    execute_call K scheme b next _ hb hBlock s result hp ticks he hh
  refine ⟨ticks+1,final,heCall,rfl,Nat.add_le_add_right hc 1,?_,hm,hi,hr⟩
  intro i j
  have h:=hw j.val j.isLt i.val i.isLt
  change readComplex result.memory output (rows*j.val+i.val)=
    readComplex start.memory source (cols*i.val+j.val) at h
  have hFinalMemory : final.memory=result.memory := callResult_memory K scheme b next result
  have hStartMemory : start.memory=s.memory := rfl
  simpa only [hFinalMemory,hStartMemory,Nat.mul_comm] using h

end NLAFFTClientStoredCandidateTransposeStage
