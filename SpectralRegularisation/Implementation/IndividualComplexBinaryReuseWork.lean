module

public import SpectralRegularisation.Implementation.ComplexProductArrayWork
public import SpectralRegularisation.Implementation.ComplexQuotientArrayWork
public import SpectralRegularisation.Implementation.RealWordSubtractWork
public import SpectralRegularisation.Implementation.PolynomialDegreeWork203502Dependency
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork
public import SpectralRegularisation.Implementation.RootChargedChainEndpointWork

@[expose] public section

/-! Attributed compatibility replay of the reviewed Cauchy44 complex binary
kernels/allocation and their old complex-subtraction view. Only namespace
and the duplicate source-alias dependency change. Programs, clocks,
domains, frames and every original proof body are retained. Zero repeated
mathematical or kernel proof credit.
Checked original kernel 6659c15abaf435f0eeab3836f41fa7eec6874908281e151e82bbd7662c44b6f6.
Checked original allocation cfc26e6089cbcb8ebe93950262c59765e6a67195ae87c459033b3d749dc4b533.
Checked original subtract view 2eb6590be970089514e04c771733906bcc0bbc36d387cd9d65e8e69683192004. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualComplexBinaryReuse

open DeterministicSpectralRegularisation NLARealWordSubtract

theorem subtract_complex_correct (N left right output : ℕ) (s : MachineState)
    (hp : s.pc=0) (hN : s.indices 0=2*N) (hLeft : s.indices 15=left)
    (hRight : s.indices 16=right) (hOutput : s.indices 17=output)
    (hSeparateLeft : output+2*N ≤ left ∨ left+2*N ≤ output)
    (hSeparateRight : output+2*N ≤ right ∨ right+2*N ≤ output) :
    ∃ ticks t,execute subtractProgram ticks s=some t ∧ Halted subtractProgram t ∧
      ticks  ≤  18*N+7 ∧
      (∀ k<N,NLAPolynomialDegree.readComplex t.memory output k=
        NLAPolynomialDegree.readComplex s.memory left k-NLAPolynomialDegree.readComplex s.memory right k) ∧
      (∀ z,z<output ∨ output+2*N ≤ z → t.memory z=s.memory z) ∧ t.indices 0=2*N ∧
      (∀ i,7  ≤  i → t.indices i=s.indices i) ∧ (∀ i,3  ≤  i → t.registers i=s.registers i) := by
  obtain ⟨ticks,t,et,ht,_pc,ct,words,mt,tn,it,rt⟩:=subtractProgram_correct (2*N) left right output
    s hp hN hLeft hRight hOutput hSeparateLeft hSeparateRight
  refine ⟨ticks,t,et,ht,by omega,?_,mt,tn,it,rt⟩
  intro k hk
  have re:=words (2*k) (by omega)
  have im : t.memory (output+2*k+1)=s.memory (left+2*k+1)-s.memory (right+2*k+1) := by
    simpa only [Nat.add_assoc] using words (2*k+1) (by omega)
  change (⟨t.memory (output+2*k),t.memory (output+2*k+1)⟩:ℂ)=_
  rw [re,im]
  rfl

open DeterministicSpectralRegularisation NLAPolynomialDegree

inductive Operation where
  | product | quotient | difference
  deriving DecidableEq

def kernel : Operation → Program
  | .product => NLAComplexProductArrayProgram.arrayProgram
  | .quotient => NLAComplexQuotientArrayProgram.arrayProgram
  | .difference => NLARealWordSubtract.subtractProgram

def inputCount : Operation → ℕ → ℕ
  | .product,N | .quotient,N => N
  | .difference,N => 2*N

def value : Operation → ℂ → ℂ → ℂ
  | .product,x,y => x*y
  | .quotient,x,y => x/y
  | .difference,x,y => x-y

def admissible : Operation → ℕ → (ℕ → ℂ) → Prop
  | .product,_,_ | .difference,_,_ => True
  | .quotient,N,y => ∀ i<N,y i≠0

def clock : Operation → ℕ → ℕ
  | .product,N => 26*N+9
  | .quotient,N => 31*N+9
  | .difference,N => 18*N+7

theorem kernel_correct (op : Operation) (N a b output : ℕ) (x y : ℕ → ℂ)
    (hSeparateA : a+2*N ≤ output ∨ output+2*N ≤ a)
    (hSeparateB : b+2*N ≤ output ∨ output+2*N ≤ b)
    (hAdmissible : admissible op N y) (initial : MachineState) (hpc : initial.pc=0)
    (hN : initial.indices 0=inputCount op N) (hA : initial.indices 15=a)
    (hB : initial.indices 16=b) (hOutput : initial.indices 17=output)
    (hX : ∀ i<N,readComplex initial.memory a i=x i)
    (hY : ∀ i<N,readComplex initial.memory b i=y i) :
    ∃ ticks final,execute (kernel op) ticks initial=some final ∧ Halted (kernel op) final ∧
      ticks ≤ clock op N ∧
      (∀ i<N,readComplex final.memory output i=value op (x i) (y i)) ∧
      (∀ z,z<output ∨ output+2*N ≤ z → final.memory z=initial.memory z) ∧
      (∀ i,42010 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,8 ≤ i → final.registers i=initial.registers i) := by
  cases op with
  | product =>
    obtain ⟨ticks,final,he,hh,ht,hpf,hcount,hw,hm,hi,hr⟩:=
      NLAComplexProductArray.arrayProgram_correct N a b output x y hSeparateA hSeparateB
        initial hpc hN hA hB hOutput hX hY
    exact ⟨ticks,final,he,hh,ht,hw,hm,hi,hr⟩
  | quotient =>
    obtain ⟨ticks,final,he,hh,ht,hpf,hcount,hw,hm,hi,hr⟩:=
      NLAComplexQuotientArray.arrayProgram_correct N a b output x y hSeparateA hSeparateB
        hAdmissible initial hpc hN hA hB hOutput hX hY
    exact ⟨ticks,final,he,hh,ht,hw,hm,fun i h=>hi i (by omega),hr⟩
  | difference =>
    obtain ⟨ticks,final,he,hh,ht,hw,hm,hcount,hi,hr⟩:=
      NLAIndividualComplexBinaryReuse.subtract_complex_correct N a b output initial
        hpc hN hA hB hOutput hSeparateA.symm hSeparateB.symm
    refine ⟨ticks,final,he,hh,ht,?_,hm,fun i h=>hi i (by omega),fun i h=>hr i (by omega)⟩
    intro i hi
    rw [hw i hi,hX i hi,hY i hi]
    rfl

open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
  NLAUniformMatrixScheduler NLAIndividualComplexBinaryReuse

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
    NLAIndividualComplexBinaryReuse.value op (x i) (y i)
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

end NLAIndividualComplexBinaryReuse
end
