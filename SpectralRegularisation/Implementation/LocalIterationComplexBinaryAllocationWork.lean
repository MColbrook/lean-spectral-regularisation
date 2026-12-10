module

public import SpectralRegularisation.Implementation.LocalIterationComplexBinaryKernelWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork
public import SpectralRegularisation.Implementation.RootChargedChainEndpointWork

@[expose] public section

/-! Actual append allocation for the three ordinary array kernels. The
operator is fixed before all runtime inputs. Nat112200..112299 is private;
the old seed, old-pole, normalization and polynomial-jet ABIs are retained. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationComplexBinaryAllocation
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
  NLAUniformMatrixScheduler NLALocalIterationComplexBinaryKernel

def saveAssignments (op : Operation) : List Assignment := [
  .literal 112290 0,.literal 112291 2,.add 112200 0 112290,.add 112217 17 112290,
  .mul 112201 112291 112200,.add 112218 112217 112201,
  match op with
  | .product | .quotient => .add 0 112200 112290
  | .difference => .add 0 112201 112290]

def returnAssignments : List Assignment := [
  .add 0 112200 112290,.add 15 112217 112290,
  .add 16 112218 112290,.add 17 112218 112290]

def sources (op : Operation) : List Program :=
  [program (saveAssignments op),kernel op,program returnAssignments]
def size (op : Operation) : ℕ := ((sources op).map List.length).sum
def binaryProgram (op : Operation) : Program := chainCode (sources op) 0 (size op)++[.halt]
def timeBudget (op : Operation) (N : ℕ) : ℕ := clock op N+14

structure Result (op : Operation) (N output : ℕ) (x y : ℕ → ℂ)
    (initial final : MachineState) : Prop where
  count : final.indices 0=N
  pointer : final.indices 15=output
  end_pointer : final.indices 16=output+2*N
  frontier : final.indices 17=output+2*N
  values : ∀ i<N,readComplex final.memory output i=
    NLALocalIterationComplexBinaryKernel.value op (x i) (y i)
  memory : ∀ z,z<output ∨ output+2*N ≤ z → final.memory z=initial.memory z
  indices : ∀ i,42010 ≤ i → (i < 112200 ∨ 112300 ≤ i) → final.indices i=initial.indices i
  registers : ∀ i,8 ≤ i → final.registers i=initial.registers i

theorem save_values (op : Operation) (s : MachineState) :
    (run (saveAssignments op) s).indices 112200=s.indices 0 ∧
    (run (saveAssignments op) s).indices 112217=s.indices 17 ∧
    (run (saveAssignments op) s).indices 112218=s.indices 17+2*s.indices 0 ∧
    (run (saveAssignments op) s).indices 112290=0 ∧
    (run (saveAssignments op) s).indices 0=inputCount op (s.indices 0) ∧
    (run (saveAssignments op) s).indices 15=s.indices 15 ∧
    (run (saveAssignments op) s).indices 16=s.indices 16 ∧
    (run (saveAssignments op) s).indices 17=s.indices 17 := by
  cases op <;> simp [run,saveAssignments,applyAssignment,destination,
    NLANaturalIndexCode.value,inputCount]

theorem return_values (N output : ℕ) (s : MachineState)
    (hN : s.indices 112200=N) (hOutput : s.indices 112217=output)
    (hEnd : s.indices 112218=output+2*N) (hZero : s.indices 112290=0) :
    (run returnAssignments s).indices 0=N ∧ (run returnAssignments s).indices 15=output ∧
    (run returnAssignments s).indices 16=output+2*N ∧
    (run returnAssignments s).indices 17=output+2*N := by
  simp [run,returnAssignments,applyAssignment,destination,NLANaturalIndexCode.value,
    hN,hOutput,hEnd,hZero]

theorem metadata_frame (op : Operation) (s : MachineState) (i : ℕ)
    (hi : 42010 ≤ i) (hout : i < 112200 ∨ 112300 ≤ i) :
    (run (saveAssignments op) s).indices i=s.indices i ∧
    (run returnAssignments s).indices i=s.indices i := by
  constructor
  · apply run_index_outside
    cases op <;> simp [saveAssignments,destination] <;> omega
  · apply run_index_outside
    simp [returnAssignments,destination]
    omega

theorem program_halted (op : Operation) (s : MachineState) (hp : s.pc=size op) :
    Halted (binaryProgram op) s := by
  have h:=instruction_at_prefix (chainCode (sources op) 0 (size op)) [] .halt
  have hLength : (chainCode (sources op) 0 (size op)).length=size op:=chainCode_length _ _ _
  rw [hLength] at h
  simpa only [Halted,binaryProgram,hp] using h

theorem binaryProgram_correct (op : Operation) (N a b output : ℕ) (x y : ℕ → ℂ)
    (hA : a+2*N ≤ output) (hB : b+2*N ≤ output) (hAdmissible : admissible op N y)
    (initial : MachineState) (hpc : initial.pc=0)
    (hN : initial.indices 0=N) (hLeft : initial.indices 15=a)
    (hRight : initial.indices 16=b) (hOutput : initial.indices 17=output)
    (hX : ∀ i<N,readComplex initial.memory a i=x i)
    (hY : ∀ i<N,readComplex initial.memory b i=y i) :
    ∃ ticks final,execute (binaryProgram op) ticks initial=some final ∧
      Halted (binaryProgram op) final ∧ final.pc=size op ∧
      ticks ≤ timeBudget op N ∧ Result op N output x y initial final := by
  let u:=run (saveAssignments op) {initial with pc:=0}
  obtain ⟨heU,hhU,hpU⟩:=program_correct (saveAssignments op) {initial with pc:=0} rfl
  have hLen : (saveAssignments op).length=7:=by cases op <;> rfl
  rw [hLen] at heU
  obtain ⟨huN,huOutput,huEnd,huZero,huCount,huLeft,huRight,huArena⟩:=save_values op {initial with pc:=0}
  have hmU : u.memory=initial.memory:=run_memory _ _
  obtain ⟨tk,k,heK,hhK,htK,hwK,hmK,hiK,hrK⟩:=kernel_correct op N a b output x y
    (Or.inl hA) (Or.inl hB) hAdmissible {u with pc:=0} rfl
    (by simpa only [hN] using huCount) (huLeft.trans hLeft) (huRight.trans hRight)
    (huArena.trans hOutput) (by simpa only [hmU] using hX) (by simpa only [hmU] using hY)
  let f:=run returnAssignments {k with pc:=0}
  have hmF : f.memory=k.memory:=run_memory _ _
  obtain ⟨heF,hhF,hpF⟩:=program_correct returnAssignments {k with pc:=0} rfl
  obtain ⟨hfN,hfOut,hfEnd,hfFront⟩:=return_values N output {k with pc:=0}
    ((hiK 112200 (by decide)).trans (huN.trans hN))
    ((hiK 112217 (by decide)).trans (huOutput.trans hOutput))
    (by rw [hiK 112218 (by decide),huEnd,hOutput,hN])
    ((hiK 112290 (by decide)).trans huZero)
  let ticks:=7+1+(tk+1+(4+1+0))
  have hTrace : ChainExecution (sources op) initial ticks f :=
    ChainExecution.cons _ _ initial u f 7 _ heU hhU
      (ChainExecution.cons _ _ u k f tk _ heK hhK
      (ChainExecution.cons _ [] k f f 4 0 heF hhF (ChainExecution.nil f)))
  let final:MachineState:={f with pc:=size op}
  have hExec : execute (binaryProgram op) ticks initial=some final :=
    NLARootChargedChainEndpoint.chain_executes (sources op) (size op) (by
      change (program (saveAssignments op) :: _) ≠ []
      intro h
      cases h) initial f ticks hpc hTrace
  refine ⟨ticks,final,hExec,program_halted op final rfl,rfl,?_,?_⟩
  · dsimp [ticks,timeBudget]
    omega
  · refine ⟨hfN,hfOut,hfEnd,hfFront,?_,?_,?_,?_⟩
    · intro i hi
      change readComplex f.memory output i=_
      rw [hmF]
      exact hwK i hi
    · intro z hz
      change f.memory z=initial.memory z
      exact (congrFun (run_memory returnAssignments _) z).trans
        ((hmK z hz).trans (congrFun hmU z))
    · intro i hi hout
      change f.indices i=initial.indices i
      exact ((metadata_frame op {k with pc:=0} i hi hout).2).trans
        ((hiK i hi).trans ((metadata_frame op {initial with pc:=0} i hi hout).1))
    · intro i hi
      change f.registers i=initial.registers i
      exact (congrFun (run_reals returnAssignments _) i).trans
        ((hrK i hi).trans (congrFun (run_reals (saveAssignments op) _) i))

theorem timeBudget_linear (op : Operation) (N : ℕ) : timeBudget op N ≤ 31*N+23 := by
  cases op <;> simp only [timeBudget,clock] <;> omega

end NLALocalIterationComplexBinaryAllocation
end
