module

public import SpectralRegularisation.Implementation.RootTerminalEstimatesWork
public import SpectralRegularisation.Implementation.LocalIterationMixedMomentConjugateLoopWork

@[expose] public section

/-! A contiguous physical complex vector is conjugated and divided
entrywise by twice its estimated norm using existing exact RAM kernels. -/
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalNominal
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLABalancedRecoveryStageSequence
  NLAPolynomialDegree NLANaturalIndexCode
open NLALocalIterationMixedMomentConjugateData

def conjSetup : List Assignment := [.literal 116090 0,.literal 116091 1,.literal 116092 2,
  .literal 116070 0,.add 116060 129000 116090,.add 116061 129002 116090,.add 116062 129003 116090]

def conjStage : Program := sequenceProgram (program conjSetup) conjugateProgram

theorem conj_correct (s : MachineState) (pc : s.pc=0)
    (sep : s.indices 129002+2*s.indices 129000≤s.indices 129003) :
    let n:=s.indices 129000
    let tmp:=s.indices 129002
    let out:=s.indices 129003
    ∃ t f,execute conjStage t s=some f ∧ Halted conjStage f ∧ t≤37*n+9 ∧
      (∀ j,j<n → NLAPolynomialDegree.readComplex f.memory out j=star (NLAPolynomialDegree.readComplex s.memory tmp j)) ∧
      (∀ k,k<out ∨ out+2*n≤k → f.memory k=s.memory k) ∧
      (∀ k,129000≤k → f.indices k=s.indices k) ∧ (∀ k,129000≤k → f.registers k=s.registers k) := by
  intro n tmp out
  let a:=run conjSetup s
  have er:=program_correct conjSetup s pc
  have cache : Cache n tmp out {a with pc:=0} := by
    constructor <;> simp [a,run,conjSetup,applyAssignment,destination,value,tmp,out,n]
  have ctr : a.indices 116070=0 := by simp [a,run,conjSetup,applyAssignment,destination,value]
  obtain ⟨t,u,eu,hu,cost,post⟩:=NLALocalIterationMixedMomentConjugateLoop.conjugateProgram_correct
    n tmp out {a with pc:=0} rfl cache ctr sep
  have ma : a.memory=s.memory:=run_memory _ _
  have ra : a.registers=s.registers:=run_reals _ _
  refine ⟨7+1+t,_,execute_sequence _ _ _ _ _ _ _ (show execute (program conjSetup) 7 s=some a from er.1) er.2.1 eu,
    halted_sequence _ _ _ hu,by omega,?_,?_,?_,?_⟩
  · intro j hj
    exact (post.words j hj).trans (congrArg (fun m=>star (NLAPolynomialDegree.readComplex m tmp j)) ma)
  · intro k hk
    exact (post.memory k hk).trans (congrFun ma k)
  · intro k hk
    apply (post.indices k (by omega) (Or.inr (by omega))).trans
    simp only [a,run,conjSetup,applyAssignment,destination,value]
    repeat rw [Function.update_of_ne (by omega)]
  · intro k hk
    exact (post.registers k (by omega)).trans (congrFun ra k)

def divSetup : Program := [.indexLiteral 6 0 1,.indexAdd 15 129003 6 2,
  .indexAdd 16 129000 6 3,.add 8 129001 129001 4,.literal 9 0 5,.halt]

def divReady (s : MachineState) : MachineState :=
  {s with
    pc:=5
    indices:=Function.update (Function.update (Function.update s.indices 6 0) 15 (s.indices 129003)) 16 (s.indices 129000)
    registers:=Function.update (Function.update s.registers 8 (2*s.registers 129001)) 9 0}

def divStage := sequenceProgram divSetup NLAComplexPolynomialScale.scaleProgram

theorem div_correct (s : MachineState) (pc : s.pc=0) (safe : 0<s.registers 129001) :
    let n:=s.indices 129000
    let out:=s.indices 129003
    let c:=s.registers 129001
    ∃ f,execute divStage (18*n+13) s=some f ∧ Halted divStage f ∧
      (∀ j,j<n → NLAPolynomialDegree.readComplex f.memory out j=NLAPolynomialDegree.readComplex s.memory out j/((2*c:ℝ):ℂ)) ∧
      (∀ k,k<out ∨ out+2*n≤k → f.memory k=s.memory k) ∧
      (∀ k,129000≤k → f.indices k=s.indices k) ∧ (∀ k,129000≤k → f.registers k=s.registers k) := by
  intro n out c
  let a:=divReady s
  have er : execute divSetup 5 s=some a := by simp [execute,divSetup,step,pc,a,divReady,two_mul]
  have hr : Halted divSetup a:=rfl
  have val : NLAPolynomialDegree.leadingValue a=((2*c:ℝ):ℂ) := by
    apply Complex.ext <;> simp [NLAPolynomialDegree.leadingValue,a,divReady,c]
  obtain ⟨u,eu,hu,_,post⟩:=NLAVectorRawScale.scaleProgram_correct n out ((2*c:ℝ):ℂ)
    {a with pc:=0} rfl (by simp [a,divReady,out]) (by simp [a,divReady,n]) val
    (Or.inr (Complex.ofReal_ne_zero.mpr (mul_pos (by norm_num) safe).ne'))
  have rr:=execute_sequence _ _ _ _ _ _ _ er hr eu
  refine ⟨_,by simpa only [divStage, show 5+1+(18*n+7)=18*n+13 by omega] using rr,
    halted_sequence _ _ _ hu,post.words,post.memory,?_,?_⟩
  · intro k hk
    apply (post.indices k (by omega)).trans
    simp [a,divReady,Function.update_of_ne (by omega : k≠15),Function.update_of_ne (by omega : k≠16),
      Function.update_of_ne (by omega : k≠6)]
  · intro k hk
    apply (post.registers k (by omega)).trans
    simp [a,divReady,Function.update_of_ne (by omega : k≠8),Function.update_of_ne (by omega : k≠9)]
end NLARootTerminalNominal
end
