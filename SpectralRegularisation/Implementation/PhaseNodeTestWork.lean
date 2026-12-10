module

public import SpectralRegularisation.Implementation.PhaseNodeProgramWork
public import SpectralRegularisation.Implementation.PhaseNodeSquaredAlgebraWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseNodeTest
open scoped Classical
open DeterministicSpectralRegularisation NLAPhaseNodeProgram NLAPhaseNodeTarget
open NLAPhaseNodeSquaredAlgebra NLAScalarNodeAvoidance

def trialReal (D : ℝ) (j : ℕ) (a b : ℂ) : ℝ := a.re-b.re*trialScale D j
def trialImag (D : ℝ) (j : ℕ) (a b : ℂ) : ℝ := a.im-b.im*trialScale D j
def failureSquared (D : ℝ) (j : ℕ) (a b : ℂ) : Prop :=
  trialReal D j a b*trialReal D j a b+trialImag D j a b*trialImag D j a b<thresholdSquared D a
def computedFlag (D : ℝ) (j : ℕ) (a b : ℂ) : ℕ := if failureSquared D j a b then 1 else 0

def testKernel : Program := [
  .indexToReal 4 1 1,.div 4 4 31 2,.literal 5 1 3,.add 4 5 4 4,
  .mul 5 29 4 5,.sub 5 27 5 6,.mul 6 30 4 7,.sub 6 28 6 8,
  .mul 5 5 5 9,.mul 6 6 6 10,.add 25 5 6 11,.literal 6 100 12,
  .mul 26 31 31 13,.mul 26 6 26 14,.div 26 23 26 15,
  .branchLT 25 26 16 17,.indexLiteral 37001 1 20,.indexLiteral 37001 0 20,
  .indexLiteral 1 0 19,.indexLiteral 37001 0 20,.halt]

def beforeTail : Program := beforeNearest++mappedNearest

theorem beforeTail_length : beforeTail.length=59 := by decide
theorem tailCode_as_map : tailCode=testKernel.map (relocateInstruction 59 .halt) := by decide

theorem as_tail_embed : nodeProgram=embedProgram beforeTail testKernel [] .halt := by
  rw [embedProgram,beforeTail_length,←tailCode_as_map]
  simp [nodeProgram,embedProgram,beforeTail,beforeNearest,mappedNearest,List.append_assoc,front_length]

theorem trial_words_squared (D : ℝ) (j : ℕ) (a b : ℂ) :
    trialReal D j a b*trialReal D j a b+trialImag D j a b*trialImag D j a b=
      squaredModulus (trialValue D j a b) := by
  simp [trialReal,trialImag,squaredModulus,trialValue]

theorem computedFlag_le_one (D : ℝ) (j : ℕ) (a b : ℂ) : computedFlag D j a b≤1 := by
  unfold computedFlag
  split_ifs <;> omega

theorem computedFlag_zero_iff (D : ℝ) (hD : 0<D) (j : ℕ) (a b : ℂ) :
    computedFlag D j a b=0 ↔ trialThreshold D a≤‖trialValue D j a b‖ := by
  have h : failureSquared D j a b ↔ ‖trialValue D j a b‖<trialThreshold D a := by
    rw [failureSquared,trial_words_squared]
    exact squared_failure_iff D hD j a b
  simp [computedFlag,h,not_lt]

def testState (s : MachineState) (D : ℝ) (j : ℕ) (a b : ℂ) : MachineState :=
  let r0:=Function.update s.registers 4 (j:ℝ)
  let r1:=Function.update r0 4 ((j:ℝ)/D)
  let r2:=Function.update r1 5 1
  let r3:=Function.update r2 4 (trialScale D j)
  let r4:=Function.update r3 5 (b.re*trialScale D j)
  let r5:=Function.update r4 5 (trialReal D j a b)
  let r6:=Function.update r5 6 (b.im*trialScale D j)
  let r7:=Function.update r6 6 (trialImag D j a b)
  let r8:=Function.update r7 5 (trialReal D j a b*trialReal D j a b)
  let r9:=Function.update r8 6 (trialImag D j a b*trialImag D j a b)
  let r10:=Function.update r9 25 (trialReal D j a b*trialReal D j a b+trialImag D j a b*trialImag D j a b)
  let r11:=Function.update r10 6 100
  let r12:=Function.update r11 26 (D*D)
  let r13:=Function.update r12 26 (100*(D*D))
  let r14:=Function.update r13 26 (thresholdSquared D a)
  {s with
    pc:=79
    registers:=r14
    indices:=Function.update s.indices 37001 (computedFlag D j a b)}

-- Finite elaboration budget for the fully expanded seventeen charged steps;
-- this does not change the machine clock or any checker runtime/fuel setting.
set_option maxHeartbeats 1000000 in
theorem testKernel_execute (D : ℝ) (hD : 0<D) (j : ℕ) (a b : ℂ) (s : MachineState)
    (hpc : s.pc=0) (hq : s.indices 1=j)
    (haR : s.registers 27=a.re) (haI : s.registers 28=a.im)
    (hbR : s.registers 29=b.re) (hbI : s.registers 30=b.im)
    (hWord : s.registers 31=D) (hNorm : s.registers 23=squaredModulus a) :
    execute testKernel 17 s=some {testState s D j a b with pc:=20} := by
  have hn : (100:ℝ)*(D*D)≠0 := by positivity
  have hDn : D≠0 := ne_of_gt hD
  by_cases hf : failureSquared D j a b
  · dsimp [failureSquared,trialReal,trialImag,trialScale,thresholdSquared] at hf
    simp (config := {maxSteps := 1000000}) [execute,step,testKernel,hpc,hq,haR,haI,hbR,hbI,hWord,hNorm,
      testState,trialReal,trialImag,trialScale,thresholdSquared,computedFlag,failureSquared,hn,hDn,hf]
  · dsimp [failureSquared,trialReal,trialImag,trialScale,thresholdSquared] at hf
    simp (config := {maxSteps := 1000000}) [execute,step,testKernel,hpc,hq,haR,haI,hbR,hbI,hWord,hNorm,
      testState,trialReal,trialImag,trialScale,thresholdSquared,computedFlag,failureSquared,hn,hDn,hf]

theorem test_execute (D : ℝ) (hD : 0<D) (j : ℕ) (a b : ℂ) (s : MachineState)
    (hpc : s.pc=59) (hq : s.indices 1=j)
    (haR : s.registers 27=a.re) (haI : s.registers 28=a.im)
    (hbR : s.registers 29=b.re) (hbI : s.registers 30=b.im)
    (hWord : s.registers 31=D) (hNorm : s.registers 23=squaredModulus a) :
    execute nodeProgram 17 s=some (testState s D j a b) := by
  let initial : MachineState := {s with pc:=0}
  have he : execute testKernel 17 initial=some {testState s D j a b with pc:=20} :=
    testKernel_execute D hD j a b initial rfl hq haR haI hbR hbI hWord hNorm
  have hStart : relocateState beforeTail.length initial=s := by
    cases s
    simp_all only [initial,relocateState,beforeTail_length,Nat.add_zero]
  have h:=embedProgram_execute beforeTail testKernel [] .halt 17 initial
    {testState s D j a b with pc:=20} he
  have hEnd : relocateState beforeTail.length {testState s D j a b with pc:=20}=testState s D j a b := rfl
  rw [hStart,hEnd] at h
  simpa only [←as_tail_embed] using h

theorem testState_output (D : ℝ) (j : ℕ) (a b : ℂ) (s : MachineState) :
    (testState s D j a b).pc=79 ∧
      (testState s D j a b).indices 37001=computedFlag D j a b ∧
      (testState s D j a b).indices 1=s.indices 1 ∧
      (testState s D j a b).memory=s.memory ∧
      (∀ i : ℕ, i≠37001 → (testState s D j a b).indices i=s.indices i) ∧
      (∀ r : ℕ, 27≤r → (testState s D j a b).registers r=s.registers r) := by
  refine ⟨rfl,by simp [testState],by simp [testState],rfl,?_,?_⟩
  · intro i hi; simp [testState,Function.update_of_ne hi]
  · intro r hr
    simp [testState,Function.update_of_ne (by omega : r≠4),
      Function.update_of_ne (by omega : r≠5),Function.update_of_ne (by omega : r≠6),
      Function.update_of_ne (by omega : r≠25),Function.update_of_ne (by omega : r≠26)]

end NLAPhaseNodeTest
