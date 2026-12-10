module

public import SpectralRegularisation.Implementation.BalancedRecoveryLaurentProgramWork

@[expose] public section

/-! Ordinary coefficient bits and original S words -> actual compact genuine
inverse. Every setup/remainder/copy trace is derived, never an input oracle. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryCompactInverseExecution
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAPolynomialHalfGcdAlgebra NLAComplexPolynomialScale
open NLABalancedRecoveryStageSequence NLABalancedRecoveryLaurentProgram
open NLABalancedRecoveryInverseExecution

def compactBudget (radix power m b : ℕ) : ℝ := inverseBudget radix power m b+
  (NLABalancedRecoveryInverseCropProgram.rootClock radix m (4*m+2):ℝ)+7

theorem compactInverseProgram_correct (radix power m b source B : ℕ)
    (hRadix : 2 ≤ radix) (hPower : 0<power) (hm : 2 ≤ m)
    (S : ℂ[X]) (hS : S.Monic) (hDegree : S.natDegree=m) (sigma : ℝ) (hsigma : 0<sigma)
    (hRoots : ∀ z : ℂ,S.IsRoot z → ‖z‖ ≤ 1-sigma ∨ 1+sigma ≤ ‖z‖)
    (hSeparate : source+2*(m+1) ≤ B) (s : MachineState) (hpc : s.pc=0)
    (hM : s.indices 32000=m) (hBits : s.indices 32010=b)
    (hSource : s.indices 32002=source) (hB : s.indices 32003=B)
    (hWords : ∀ i < m+1,readComplex s.memory source i=S.coeff i) :
    let K:=recoveryDepth b m
    let D:=(1+X^(2^K))%S
    let T:=partialTransform 0 S D
    let q:=(scaledPolynomial T.b (act T S D).1.leadingCoeff)%ₘS
    ∃ ticks final A,execute (compactInverseProgram radix power) ticks s=some final ∧
      Halted (compactInverseProgram radix power) final ∧ B ≤ A ∧
      final.indices 0=m ∧
      final.indices 16=NLABalancedRecoveryInverseCropProgram.compactBase radix m (4*m+2) A ∧
      final.indices 17=NLABalancedRecoveryInverseCropProgram.workspaceEnd radix m (4*m+2) A ∧
      q.degree<(m:WithBot ℕ) ∧ S∣D*q-1 ∧
      (∀ i < m,readComplex final.memory (final.indices 16) i=q.coeff i) ∧
      (∀ i < m+1,readComplex final.memory source i=S.coeff i) ∧
      final.indices 32001=K ∧ final.indices 32012=2^K ∧ final.indices 32010=b ∧
      (∀ x,x<B ∨ final.indices 17 ≤ x → final.memory x=s.memory x) ∧
      (∀ r,16020 ≤ r → r∉NLABalancedRecoveryDepthCalls.indexScratch →
        r∉NLADyadicRecoveryPowerExecution.indexScratch →
        r∉[32013,32004,32005,32006] → r∉[32007,32008,32013,32014,32015,32016,32017] →
        final.indices r=s.indices r) ∧
      (∀ r,70 ≤ r → final.registers r=s.registers r) ∧ (ticks:ℝ) ≤ compactBudget radix power m b := by
  dsimp only
  let K:=recoveryDepth b m
  let D:=(1+X^(2^K))%S
  let T:=partialTransform 0 S D
  let Bpoly:=scaledPolynomial T.b (act T S D).1.leadingCoeff
  let q:=Bpoly%ₘS
  obtain ⟨ti,u,hIRun,hIHalt,hICount,hIRow,hIBDegree,hIBWords,hInverse,hIBEnd,hIFront,
    hIK,hIN,hIBits,hIMemory,hIIndices,hIReals,hIClock⟩:=
    inverseProgram_correct radix power m b source B hRadix hPower hm S hS hDegree sigma hsigma
      hRoots hSeparate s hpc hM hBits hSource hB hWords
  let A:=u.indices 18
  let c:=run cropAssignments {u with pc:=0}
  obtain ⟨hCB,hCN,hCA,hCMemory,hCReals,hCIndices⟩:=crop_setup_values u
  have hCMemory' : c.memory=u.memory:=hCMemory
  obtain ⟨hSetup,hSetupHalt,hSetupPc⟩:=program_correct cropAssignments {u with pc:=0} rfl
  have hUM : u.indices 32000=m :=
    (hIIndices 32000 (by decide) (by simp [NLABalancedRecoveryDepthCalls.indexScratch])
      (by simp [NLADyadicRecoveryPowerExecution.indexScratch])).trans hM
  have hUSource : u.indices 32002=source :=
    (hIIndices 32002 (by decide) (by simp [NLABalancedRecoveryDepthCalls.indexScratch])
      (by simp [NLADyadicRecoveryPowerExecution.indexScratch])).trans hSource
  have hM' : c.indices 32000=m := (hCIndices 32000 (by decide)).trans hUM
  have hSource' : c.indices 32002=source := (hCIndices 32002 (by decide)).trans hUSource
  have hN' : c.indices 32005=4*m+2:=hCN.trans hIRow
  have hSWords : ∀ i < m+1,readComplex c.memory source i=S.coeff i := by
    intro i hi
    have hre:=hIMemory (source+2*i) (Or.inl (by omega))
    have him:=hIMemory (source+2*i+1) (Or.inl (by omega))
    rw [hCMemory']
    simpa only [readComplex,hre,him] using hWords i hi
  have hBWords : ∀ i < 4*m+2,readComplex c.memory (u.indices 19) i=Bpoly.coeff i := by
    rw [hCMemory']
    exact hIBWords
  obtain ⟨tc,v,hCRun,hCHalt,hCPc,hCClock,hCCount,hCBase,hCFront,hCOutput,hCStored,
    hQWords,hSModel,hCropMemory,hCropIndices,hCropReals⟩:=
    NLABalancedRecoveryInverseCropExecution.rootProgram_correct radix m (4*m+2) source (u.indices 19) A
      hRadix (by omega) S Bpoly hS hDegree hIBDegree (hSeparate.trans hIFront) (by exact le_of_eq hIBEnd)
      {c with pc:=0} rfl hM' hN' hSource' hCB hCA hSWords hBWords
  have hEntry:=execute_sequence (program cropAssignments)
    (NLABalancedRecoveryInverseCropProgram.rootProgram radix) {u with pc:=0} c v 4 tc
    (by simpa only [assignment_lengths.1] using hSetup) hSetupHalt hCRun
  let w:=relocateState (program cropAssignments).length v
  have hEntryHalt : Halted (cropEntry radix) w:=halted_sequence _ _ v hCHalt
  have hAll:=execute_sequence (NLABalancedRecoveryInverseProgram.inverseProgram radix power)
    (cropEntry radix) s u w ti (4+1+tc) hIRun hIHalt hEntry
  let final:=relocateState (NLABalancedRecoveryInverseProgram.inverseProgram radix power).length w
  have hHalt : Halted (compactInverseProgram radix power) final:=halted_sequence _ _ w hEntryHalt
  have hQDegree : q.degree<(m:WithBot ℕ) := by
    simpa only [q,degree_eq_natDegree hS.ne_zero,hDegree] using degree_modByMonic_lt Bpoly hS
  have hQInverse : S∣D*q-1:=
    NLABalancedCircleInverseResidueAlgebra.inverse_modByMonic_congruence S D Bpoly hInverse
  have hAE : A ≤ NLABalancedRecoveryInverseCropProgram.workspaceEnd radix m (4*m+2) A := by
    have h:=NLABalancedRecoveryInverseCropData.compact_base_after_remainder radix m (4*m+2) A (by omega)
    unfold NLABalancedRecoveryInverseCropProgram.workspaceEnd
    omega
  have hFinalK : final.indices 32001=K := (hCropIndices 32001 (by decide) (by decide)).trans
    ((hCIndices 32001 (by decide)).trans hIK)
  have hFinalN : final.indices 32012=2^K := (hCropIndices 32012 (by decide) (by decide)).trans
    ((hCIndices 32012 (by decide)).trans hIN)
  have hFinalBits : final.indices 32010=b := (hCropIndices 32010 (by decide) (by decide)).trans
    ((hCIndices 32010 (by decide)).trans hIBits)
  refine ⟨ti+1+(4+1+tc),final,A,hAll,hHalt,hIFront,hCCount,hCBase,hCFront,hQDegree,hQInverse,
    hQWords,hSModel,hFinalK,hFinalN,hFinalBits,?_,?_,?_,?_⟩
  · intro x hx
    have hx' : x<B ∨ NLABalancedRecoveryInverseCropProgram.workspaceEnd radix m (4*m+2) A ≤ x := by
      simpa only [final,w,relocateState,hCFront] using hx
    have h1 : x<A ∨ NLABalancedRecoveryInverseCropProgram.workspaceEnd radix m (4*m+2) A ≤ x :=
      hx'.imp (fun h=>h.trans_le hIFront) id
    have h2 : x<B ∨ A ≤ x:=hx'.imp id (fun h=>hAE.trans h)
    exact (hCropMemory x h1).trans ((congrFun hCMemory x).trans (hIMemory x h2))
  · intro r hr hDepth hPower' hSetup' hCrop
    exact (hCropIndices r (by omega) hCrop).trans ((hCIndices r hSetup').trans
      (hIIndices r hr hDepth hPower'))
  · intro r hr
    exact (hCropReals r (by omega)).trans ((congrFun hCReals r).trans (hIReals r hr))
  · have hc : (tc:ℝ) ≤ (NLABalancedRecoveryInverseCropProgram.rootClock radix m (4*m+2):ℝ)+1 := by
      exact_mod_cast hCClock
    unfold compactBudget
    push_cast
    linarith only [hIClock,hc]

end NLABalancedRecoveryCompactInverseExecution
end
