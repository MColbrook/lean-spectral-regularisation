module

public import SpectralRegularisation.Implementation.BalancedRecoveryCompactInverseExecutionWork

@[expose] public section

/-! Actual ordinary coefficient bits -> computed denominator -> genuine GCD
inverse -> executed compact remainder -> complete weighted Laurent row.
Factorizations occur only in universal output mathematics, never the code.
No prepared derivative, inverse, capacity, power table, row or trace input. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryLaurentExecution
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAPolynomialHalfGcdAlgebra NLAComplexPolynomialScale
open NLABalancedRecoveryStageSequence NLABalancedRecoveryLaurentProgram
open NLABalancedRecoveryInverseExecution NLABalancedRecoveryCompactInverseExecution
open scoped BigOperators

def laurentBudget (radix power m b : ℕ) : ℝ := compactBudget radix power m b+
  (NLABrentKungRawLaurentRowProgram.rawRowClock radix m:ℝ)+8

theorem raw_workspace_base_le (radix m B : ℕ) :
    B ≤ NLABrentKungRawLaurentRowProgram.workspaceEnd radix m B := by
  unfold NLABrentKungRawLaurentRowProgram.workspaceEnd
    NLABrentKungRawLaurentRowProgram.localWorkspace NLABrentKungRawLaurentRowProgram.derivativeBase
    NLABrentKungLaurentPreparationProgram.workspaceEnd NLABrentKungLaurentPreparationProgram.reciprocalBase
    NLABrentKungLaurentRowProgram.workspaceEnd NLABrentKungLaurentRowProgram.productBase
    NLABrentKungLaurentRowProgram.paddedBase NLABrentKungLaurentRowProgram.reversedBase
    NLABrentKungModularProductProgram.workspaceEnd NLABrentKungLaurentRowProgram.modularWorkspace
  omega

theorem laurentProgram_correct (radix power m b source B : ℕ)
    (hRadix : 2 ≤ radix) (hPower : 0<power) (hm : 2 ≤ m)
    (S : ℂ[X]) (hS : S.Monic) (hDegree : S.natDegree=m) (sigma : ℝ) (hsigma : 0<sigma)
    (hRoots : ∀ z : ℂ,S.IsRoot z → ‖z‖ ≤ 1-sigma ∨ 1+sigma ≤ ‖z‖)
    (hSeparate : source+2*(m+1) ≤ B) (s : MachineState) (hpc : s.pc=0)
    (hM : s.indices 32000=m) (hBits : s.indices 32010=b)
    (hSource : s.indices 32002=source) (hB : s.indices 32003=B)
    (hWords : ∀ i < m+1,readComplex s.memory source i=S.coeff i) :
    let K:=recoveryDepth b m
    ∃ ticks final A,execute (laurentProgram radix power) ticks s=some final ∧
      Halted (laurentProgram radix power) final ∧ B ≤ A ∧
      final.indices 0=m ∧
      final.indices 16=NLABalancedRecoveryInverseCropProgram.compactBase radix m (4*m+2) A ∧
      final.indices 17=NLABrentKungRawLaurentRowProgram.workspaceEnd radix m
        (NLABalancedRecoveryInverseCropProgram.workspaceEnd radix m (4*m+2) A) ∧
      (∀ roots : Fin m→ℂ,S=NLABrentKungTraceFunctional.rootPolynomial roots → ∀ j < m,
        readComplex final.memory (final.indices 16) j=
          ∑ i,NLABalancedCirclePowerWeight.weightedPower (roots i) (2^K) j) ∧
      (∀ i < m+1,readComplex final.memory source i=S.coeff i) ∧
      final.indices 32001=K ∧ final.indices 32012=2^K ∧ final.indices 32010=b ∧
      (∀ x,x<B ∨ final.indices 17 ≤ x → final.memory x=s.memory x) ∧
      (∀ r,16020 ≤ r → r∉NLABalancedRecoveryDepthCalls.indexScratch →
        r∉NLADyadicRecoveryPowerExecution.indexScratch →
        r∉[32013,32004,32005,32006] → r∉[32007,32008,32013,32014,32015,32016,32017] →
        final.indices r=s.indices r) ∧
      (∀ r,70 ≤ r → final.registers r=s.registers r) ∧ (ticks:ℝ) ≤ laurentBudget radix power m b := by
  dsimp only
  let K:=recoveryDepth b m
  let D:=(1+X^(2^K))%S
  let T:=partialTransform 0 S D
  let q:=(scaledPolynomial T.b (act T S D).1.leadingCoeff)%ₘS
  obtain ⟨ti,u,A,hIRun,hIHalt,hBA,hICount,hIOut,hIFront,hQDegree,hInverse,hQWords,hSModel,
    hIK,hIN,hIBits,hIMemory,hIIndices,hIReals,hIClock⟩:=
    compactInverseProgram_correct radix power m b source B hRadix hPower hm S hS hDegree sigma hsigma
      hRoots hSeparate s hpc hM hBits hSource hB hWords
  let output:=NLABalancedRecoveryInverseCropProgram.compactBase radix m (4*m+2) A
  let arena:=NLABalancedRecoveryInverseCropProgram.workspaceEnd radix m (4*m+2) A
  have hAOut : A ≤ output := by
    have h:=NLABalancedRecoveryInverseCropData.compact_base_after_remainder radix m (4*m+2) A (by omega)
    omega
  have hOutArena : output+2*m=arena:=rfl
  have hUM : u.indices 32000=m :=
    (hIIndices 32000 (by decide) (by simp [NLABalancedRecoveryDepthCalls.indexScratch])
      (by simp [NLADyadicRecoveryPowerExecution.indexScratch]) (by decide) (by decide)).trans hM
  have hUSource : u.indices 32002=source :=
    (hIIndices 32002 (by decide) (by simp [NLABalancedRecoveryDepthCalls.indexScratch])
      (by simp [NLADyadicRecoveryPowerExecution.indexScratch]) (by decide) (by decide)).trans hSource
  let c:=run rowAssignments {u with pc:=0}
  obtain ⟨hE,hQ,hModulus,hOut,hArena,hCMemory,hCReals,hCIndices⟩:=
    row_setup_values m source output arena u hUM hUSource hIOut hIFront
  have hCMemory' : c.memory=u.memory:=hCMemory
  obtain ⟨hSetup,hSetupHalt,hSetupPc⟩:=program_correct rowAssignments {u with pc:=0} rfl
  have hBefore : source+2*(m+1) ≤ arena := by omega
  have hRWords : ∀ i < m,readComplex c.memory output i=q.coeff i := by
    rw [hCMemory']
    simpa only [hIOut] using hQWords
  have hMWords : ∀ i < m+1,readComplex c.memory source i=S.coeff i := by
    rw [hCMemory']
    exact hSModel
  obtain ⟨tr,v,hRRun,hRHalt,hRPc,hRClock,hRCount,hROut,hRFront,hRWords',hRMemory,hRIndices,hRReals⟩:=
    NLABrentKungRawLaurentRowExecution.rawRowProgram_correct radix m output source output arena
      hRadix (by omega) (le_of_eq hOutArena) hBefore (le_of_eq hOutArena) q S hS hDegree hQDegree
      {c with pc:=0} rfl hE hQ hModulus hOut hArena hRWords hMWords
  have hEntry:=execute_sequence (program rowAssignments)
    (NLABrentKungRawLaurentRowProgram.rawRowProgram radix) {u with pc:=0} c v 6 tr
    (by simpa only [assignment_lengths.2] using hSetup) hSetupHalt hRRun
  let w:=relocateState (program rowAssignments).length v
  have hEntryHalt : Halted (rowEntry radix) w:=halted_sequence _ _ v hRHalt
  have hAll:=execute_sequence (compactInverseProgram radix power) (rowEntry radix)
    s u w ti (6+1+tr) hIRun hIHalt hEntry
  let final:=relocateState (compactInverseProgram radix power).length w
  have hHalt : Halted (laurentProgram radix power) final:=halted_sequence _ _ w hEntryHalt
  have hEnd : arena ≤ NLABrentKungRawLaurentRowProgram.workspaceEnd radix m arena:=raw_workspace_base_le radix m arena
  have hMemory : ∀ x,x<B ∨ final.indices 17 ≤ x → final.memory x=s.memory x := by
    intro x hx
    have hx' : x<B ∨ NLABrentKungRawLaurentRowProgram.workspaceEnd radix m arena ≤ x := by
      simpa only [final,w,relocateState,hRFront] using hx
    have hInput : x<B ∨ u.indices 17 ≤ x := by
      rw [hIFront]
      exact hx'.imp id (fun h=>hEnd.trans h)
    have hOutside : x<output ∨ output+2*m ≤ x := by
      rcases hx' with h|h
      · exact Or.inl (h.trans_le (hBA.trans hAOut))
      · exact Or.inr (hOutArena.le.trans (hEnd.trans h))
    have hWork : x<arena ∨ NLABrentKungRawLaurentRowProgram.workspaceEnd radix m arena ≤ x := by
      rcases hx' with h|h
      · exact Or.inl (h.trans_le (hBA.trans (hAOut.trans (by omega))))
      · exact Or.inr h
    exact (hRMemory x hOutside hWork).trans ((congrFun hCMemory x).trans (hIMemory x hInput))
  have hFinalK : final.indices 32001=K := (hRIndices 32001 (by decide)).trans
    ((hCIndices 32001 (by decide)).trans hIK)
  have hFinalN : final.indices 32012=2^K := (hRIndices 32012 (by decide)).trans
    ((hCIndices 32012 (by decide)).trans hIN)
  have hFinalBits : final.indices 32010=b := (hRIndices 32010 (by decide)).trans
    ((hCIndices 32010 (by decide)).trans hIBits)
  refine ⟨ti+1+(6+1+tr),final,A,hAll,hHalt,hBA,hRCount,hROut,hRFront,?_,?_,hFinalK,hFinalN,
    hFinalBits,hMemory,?_,?_,?_⟩
  · intro roots hFactor j hj
    have hInv : NLABrentKungTraceFunctional.rootPolynomial roots∣
        ((1+X^(2^K))%(NLABrentKungTraceFunctional.rootPolynomial roots))*q-1 := by
      simpa only [←hFactor] using hInverse
    have h:=NLABalancedCircleLaurentIdentity.weighted_laurent_coefficient roots (2^K) j hj q hInv
    have h' : (NLABrentKungLaurentAlgebra.laurentRow m ((S.derivative*q)%S) S).coeff j=
        ∑ i,NLABalancedCirclePowerWeight.weightedPower (roots i) (2^K) j := by
      simpa only [←hFactor] using h
    have hBase : final.indices 16=output:=hROut
    rw [hBase]
    exact (hRWords' j hj).trans h'
  · intro i hi
    have hre:=hMemory (source+2*i) (Or.inl (by omega))
    have him:=hMemory (source+2*i+1) (Or.inl (by omega))
    simpa only [readComplex,hre,him] using hWords i hi
  · intro r hr hDepth hPower' hSetup' hCrop
    have hRow : r∉[32013,3000,3001,3002,3003,3004] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      have hn : r≠32013 := by intro h;subst r;exact hSetup' (by decide)
      omega
    exact (hRIndices r (by omega)).trans ((hCIndices r hRow).trans
      (hIIndices r hr hDepth hPower' hSetup' hCrop))
  · intro r hr
    exact (hRReals r (by omega)).trans ((congrFun hCReals r).trans (hIReals r hr))
  · have hc : (tr:ℝ) ≤ (NLABrentKungRawLaurentRowProgram.rawRowClock radix m:ℝ) := by
      exact_mod_cast hRClock
    unfold laurentBudget
    push_cast
    linarith only [hIClock,hc]

end NLABalancedRecoveryLaurentExecution
end
