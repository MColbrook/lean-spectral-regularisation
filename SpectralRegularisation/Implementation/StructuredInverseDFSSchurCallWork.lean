module

public import SpectralRegularisation.Implementation.StructuredInverseDFSCallArgumentsWork
public import SpectralRegularisation.Implementation.StructuredInverseSchurClientWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInverseDFSSchurCall
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler NLARectangularCropRoot
  NLAStructuredInverseDFSLayout NLAStructuredInverseDFSLayoutProgram NLAStructuredInverseDFSPreparationModel
  NLAStructuredInverseDFSProgram NLAStructuredInverseDFSCallArguments
  NLAStructuredInverseSchurModel NLAStructuredInverseSchurRepresentation
open scoped ComplexOrder

def schurCallSources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program :=
  [program schurArguments,NLAStructuredInverseSchurProgram.schurProgram scheme]

def schurCallClock (q R N n w base : ℕ) : ℕ :=
  NLAStructuredInverseSchurProgram.schurClock q R (firstData N n w base)+15

/-- Ordinary parent metadata is marshalled with charged index instructions.
The actual first-child inverse then feeds the positive Schur program. -/
theorem schur_call_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (N n w base : ℕ) (hSize : N=n+n) (s : MachineState)
    (hCore : CoreInputs N n w base s) (hCache : CacheValues N n w base s) (M : CMatrix n)
    (hKM : readRect s.memory (principal N n w base) n n*M=1)
    (hMK : M*readRect s.memory (principal N n w base) n n=1)
    (hDisp : OriginalDisplacement (firstData N n w base) s.memory M)
    (hPositive : (fromBlocks M (readRect s.memory (upper N n w base) n n)
      (readRect s.memory (lower N n w base) n n) (readRect s.memory (lowerRight N n w base) n n)).PosDef)
    (hApart : ∀ i j : Fin n, leftValues (firstData N n w base) s.memory i ≠ rightValues (firstData N n w base) s.memory j)
    (hInjective : Function.Injective (rightValues (firstData N n w base) s.memory)) :
    ∃ ticks final, ChainExecution (schurCallSources scheme) s ticks final ∧ ticks ≤ schurCallClock q R N n w base ∧
      (readRect final.memory (NLAStructuredInverseSchurProgram.schurBase (firstData N n w base)) n n).PosDef ∧
      diagonal (fun i : Fin n => rightValues (firstData N n w base) final.memory i)*
        readRect final.memory (NLAStructuredInverseSchurProgram.schurBase (firstData N n w base)) n n-
      readRect final.memory (NLAStructuredInverseSchurProgram.schurBase (firstData N n w base)) n n*
        diagonal (fun i : Fin n => rightValues (firstData N n w base) final.memory i) =
      readRect final.memory (NLAStructuredInverseSchurProgram.schurU (firstData N n w base)) n w*
        readRect final.memory (NLAStructuredInverseSchurProgram.schurV (firstData N n w base)) w n ∧
      readRect final.memory (NLAStructuredInverseSchurProgram.schurBase (firstData N n w base)) n n=S (firstData N n w base) s.memory ∧
      readRect final.memory (NLAStructuredInverseSchurProgram.upperSolve (firstData N n w base)) n n=P (firstData N n w base) s.memory ∧
      readRect final.memory (NLAStructuredInverseSchurProgram.lowerSolve (firstData N n w base)) n n=Q (firstData N n w base) s.memory ∧
      LiveValues (firstData N n w base) s.memory final ∧ CoreInputs N n w base final ∧ CacheValues N n w base final ∧
      (∀ x, x < firstBase N n w base ∨ NLAStructuredInverseSchurTrace.workspaceEnd q R (firstData N n w base) ≤ x → final.memory x=s.memory x) ∧
      (∀ i, 6000 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i=s.registers i) := by
  let ready := run schurArguments {s with pc:=0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct schurArguments {s with pc:=0} rfl
  have hBound : ∀ a ∈ schurArguments, destination a < 6000 := by simp [schurArguments,destination]
  have hiArgs := arguments_high_frame schurArguments s hBound
  have hmArgs : ready.memory=s.memory := run_memory _ _
  have hrArgs : ready.registers=s.registers := run_reals _ _
  have hInputs := schur_arguments_inputs N n w base s hCore hCache
  have hInputsPC : NLAStructuredInverseSchurProgram.Inputs (firstData N n w base) {ready with pc:=0} :=
    NLAStructuredInverseSchurSetup.Inputs.transfer (firstData N n w base) hInputs (by intros;rfl)
  have hReadyKM : readRect ready.memory (principal N n w base) n n*M=1 := by rw [hmArgs];exact hKM
  have hReadyMK : M*readRect ready.memory (principal N n w base) n n=1 := by rw [hmArgs];exact hMK
  have hReadyDisp : OriginalDisplacement (firstData N n w base) ready.memory M := by rw [hmArgs];exact hDisp
  have hReadyPositive : (fromBlocks M (readRect ready.memory (upper N n w base) n n)
      (readRect ready.memory (lower N n w base) n n) (readRect ready.memory (lowerRight N n w base) n n)).PosDef := by
    rw [hmArgs];exact hPositive
  have hReadyApart : ∀ i j : Fin n, leftValues (firstData N n w base) ready.memory i ≠ rightValues (firstData N n w base) ready.memory j := by
    rw [hmArgs];exact hApart
  have hReadyInjective : Function.Injective (rightValues (firstData N n w base) ready.memory) := by
    rw [hmArgs];exact hInjective
  obtain ⟨ticks,final,he,hh,ht,hPos,hD,hS,hP,hQ,hCaches,hLive,hm,hi,hr⟩ :=
    NLAStructuredInverseSchurClient.schurProgram_positive_next scheme hq (firstData N n w base)
      {ready with pc:=0} rfl hInputsPC (firstData_layout N n w base hSize) M
      hReadyKM hReadyMK hReadyDisp hReadyPositive hReadyApart hReadyInjective
  rw [hmArgs] at hS hP hQ hLive
  have hHigh (i : ℕ) (hlo : 6000 ≤ i) : final.indices i=s.indices i :=
    (hi i (by omega)).trans (hiArgs i hlo)
  have hTail := ChainExecution.cons (NLAStructuredInverseSchurProgram.schurProgram scheme) [] ready final final ticks 0 he hh (ChainExecution.nil final)
  have hAll := ChainExecution.cons (program schurArguments) _ s ready final 13 _ heArgs hhArgs hTail
  refine ⟨13+1+(ticks+1+0),final,hAll,by unfold schurCallClock;omega,hPos,hD,hS,hP,hQ,hLive,?_,?_,?_,hHigh,?_⟩
  · exact CoreInputs.transfer N n w base hCore (by intro i hlo hhi;exact hHigh i hlo)
  · exact NLAStructuredInverseDFSGatherProgram.CacheValues.transfer N n w base hCache (by intro i hlo hhi;exact hHigh i hlo)
  · intro x hx;exact (hm x hx).trans (congrFun hmArgs x)
  · intro i hlo;exact (hr i hlo).trans (congrFun hrArgs i)

end NLAStructuredInverseDFSSchurCall
