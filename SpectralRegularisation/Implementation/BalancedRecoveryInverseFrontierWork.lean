module

public import SpectralRegularisation.Implementation.BalancedRecoveryInverseExecutionWork
public import SpectralRegularisation.Implementation.BalancedRecoveryLaurentAccuracyWork
public import SpectralRegularisation.Implementation.PolynomialFullGcdFrontierExecutionWork

@[expose] public section

/-! SAME-code denominator and genuine inverse, now retaining the actual
GCD front upper bound. Coefficient-bit depth is computed and its arena reused;
no 2^K-length array or supplied allocation/time/trace is introduced.
The static power=2 proof is instantiated by rfl in the fixed4/2 caller.
Attribution: original inverse execution argument reused unchanged credit0. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryInverseFrontier
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
  NLAPolynomialHalfGcdAlgebra NLAComplexPolynomialScale
  NLABalancedRecoveryInverseProgram NLABalancedRecoveryGcdRow
  NLABalancedRecoveryInverseExecution

theorem inverseProgram_correct (radix power m b source B : ℕ)
    (hRadix : 2≤radix) (hPower : 0<power) (hFixed : power=2) (hm : 2≤m)
    (S : ℂ[X]) (hS : S.Monic) (hDegree : S.natDegree=m)
    (sigma : ℝ) (hsigma : 0<sigma)
    (hRoots : ∀ z : ℂ,S.IsRoot z → ‖z‖≤1-sigma ∨ 1+sigma≤‖z‖)
    (hSeparate : source+2*(m+1)≤B) (s : MachineState) (hpc : s.pc=0)
    (hM : s.indices 32000=m) (hBits : s.indices 32010=b)
    (hSource : s.indices 32002=source) (hB : s.indices 32003=B)
    (hWords : ∀ i < m+1,readComplex s.memory source i=S.coeff i) :
    let K:=recoveryDepth b m
    let D:=(1+X^(2^K))%S
    let T:=partialTransform 0 S D
    let Bpoly:=scaledPolynomial T.b (act T S D).1.leadingCoeff
    ∃ ticks final,execute (inverseProgram radix power) ticks s=some final ∧
      Halted (inverseProgram radix power) final ∧ final.indices 0=1 ∧ final.indices 17=4*m+2 ∧
      Bpoly.degree<((4*m+2:ℕ):WithBot ℕ) ∧
      (∀ i < 4*m+2,readComplex final.memory (final.indices 19) i=Bpoly.coeff i) ∧
      S∣D*Bpoly-1 ∧ final.indices 19+2*(4*m+2)=final.indices 18 ∧ B≤final.indices 18 ∧
      final.indices 32001=K ∧ final.indices 32012=2^K ∧ final.indices 32010=b ∧
      (∀ x,x < B ∨ final.indices 18≤x → final.memory x=s.memory x) ∧
      (∀ r,16020≤r → r∉NLABalancedRecoveryDepthCalls.indexScratch →
        r∉NLADyadicRecoveryPowerExecution.indexScratch → final.indices r=s.indices r) ∧
      (∀ r,70≤r → final.registers r=s.registers r) ∧ (ticks:ℝ) ≤ inverseBudget radix power m b ∧
      final.indices 18 ≤ NLAPolynomialFullGcdFrontierExecution.monicFront (2*m+1)
        (NLADyadicRecoveryPowerProgram.workspaceEnd radix m B) := by
  dsimp only
  let K:=recoveryDepth b m
  let D:=(1+X^(2^K))%S
  let A:=NLADyadicRecoveryPowerProgram.workspaceEnd radix m B
  obtain ⟨td,u,hDRun,hDClock,hDHalt,hDEnd,hDCount,hDBase,hDFront,hDK,hDN,hDBits,hDWords,hDMemory,hDIndices,hDReals⟩:=
    NLAComputedRecoveryDenominatorExecution.computedProgram_correct radix m b source B hRadix hm S hS
      hDegree hSeparate s hpc hM hBits hSource hB hWords
  have hEmbedD:=embedProgram_execute [] (NLAComputedRecoveryDenominatorProgram.computedProgram radix)
    (afterDenominator radix power) (denominatorReturn radix) td s u hDRun
  rw [←as_denominator_embed radix power] at hEmbedD
  simp only [List.length_nil,relocateState,Nat.zero_add] at hEmbedD
  have hJumpD:=denominator_jump radix power u hDHalt
  simp only [relocateState,Nat.zero_add] at hJumpD
  let v : MachineState:={u with pc:=(NLAComputedRecoveryDenominatorProgram.computedProgram radix).length}
  have hFirst:=NLAScalarTrialSelector.execute_trans _ td 1 s u v hEmbedD hJumpD
  have hVM : v.indices 32000=m :=
    (hDIndices 32000 (by decide) (by simp [NLABalancedRecoveryDepthCalls.indexScratch])
      (by simp [NLADyadicRecoveryPowerExecution.indexScratch])).trans hM
  have hVS : v.indices 32002=source :=
    (hDIndices 32002 (by decide) (by simp [NLABalancedRecoveryDepthCalls.indexScratch])
      (by simp [NLADyadicRecoveryPowerExecution.indexScratch])).trans hSource
  have hVB : v.indices 32003=B :=
    (hDIndices 32003 (by decide) (by simp [NLABalancedRecoveryDepthCalls.indexScratch])
      (by simp [NLADyadicRecoveryPowerExecution.indexScratch])).trans hB
  let w:=run gcdAssignments {v with pc:=0}
  obtain ⟨hSetup,hSetupHalt,hSetupPc⟩:=program_correct gcdAssignments {v with pc:=0} rfl
  have hSetupValues:=gcd_setup_values m source B A v hVM hVS hVB hDFront
  have hEmbedSetup:=embedProgram_execute (denominatorPrefix radix) setupProgram
    ((NLAPolynomialFullGcdMonicRoot.monicGcdProgram power).map (relocateInstruction
      ((NLAComputedRecoveryDenominatorProgram.computedProgram radix).length+8) .halt))
    (gcdReturn radix) 7 {v with pc:=0} w hSetup
  rw [←as_setup_embed radix power,denominatorPrefix_length] at hEmbedSetup
  have hSetupStart : relocateState (NLAComputedRecoveryDenominatorProgram.computedProgram radix).length
      {v with pc:=0}=v := by
    rw [relocate_reset]
  rw [hSetupStart] at hEmbedSetup
  have hJumpSetup:=setup_jump radix power w hSetupHalt
  let ready : MachineState:={w with pc:=(NLAComputedRecoveryDenominatorProgram.computedProgram radix).length+8}
  have hSecond:=NLAScalarTrialSelector.execute_trans _ (td+1) 7 s v _ hFirst hEmbedSetup
  have hThird:=NLAScalarTrialSelector.execute_trans _ ((td+1)+7) 1 s _ ready hSecond hJumpSetup
  have hPrefix : execute (inverseProgram radix power) (td+9) s=some ready := by
    simpa only [show ((td+1)+7)+1=td+9 by omega] using hThird
  have hReadyMemory : ready.memory=u.memory:=run_memory gcdAssignments {v with pc:=0}
  have hReadyReals : ready.registers=u.registers:=run_reals gcdAssignments {v with pc:=0}
  have hSpan : B+2*m≤A := by
    have hMul:=Nat.mul_le_mul_right m (show 2≤335*radix+54 by omega)
    dsimp only [A,NLADyadicRecoveryPowerProgram.workspaceEnd]
    omega
  have hBA : B≤A:=by omega
  have hSModel : ∀ i < m+1,readComplex ready.memory source i=S.coeff i := by
    rw [hReadyMemory]
    exact NLADyadicRecoveryPowerLoop.modulus_words_of_frame m source B hSeparate S s u hWords
      (fun x hx=>hDMemory x (Or.inl hx))
  have hDModel : ∀ i < m,readComplex ready.memory B i=D.coeff i := by
    rw [hReadyMemory]
    exact hDWords
  have hDdegree : D.degree<(m:WithBot ℕ) := by
    simpa only [D,degree_eq_natDegree hS.ne_zero,hDegree] using
      degree_mod_lt (1+X^(2^K):ℂ[X]) hS.ne_zero
  have hCoprime : IsCoprime S D:=NLABalancedCircleInverseResidueAlgebra.separated_residue_coprime
    S (2^K) (by positivity) sigma hsigma hRoots
  obtain ⟨tg,z,hGRun,hGHalt,hGCount,hGRow,hGBDegree,hGBWords,hInverse,hGEnd,hGAEnd,hGMemory,hGIndices,hGReals,hGClock⟩:=
    gcd_row_correct power m source B A hPower S D hS hDegree hDdegree hCoprime
      {ready with pc:=0} rfl hSetupValues.1 hSetupValues.2.1 hSetupValues.2.2.1
      hSetupValues.2.2.2.1 hSetupValues.2.2.2.2.1 (by omega) hSpan hSModel hDModel
  obtain ⟨tgBound,zBound,hGBRun,hGBHalt,hGBUpper⟩:=
    NLAPolynomialFullGcdFrontierExecution.monicGcdProgram_frontier power (m+1) m source B A hPower hFixed S D
      (by rw [degree_eq_natDegree hS.ne_zero,hDegree];exact_mod_cast Nat.lt_succ_self m)
      hDdegree hS.ne_zero (degree_to_order m S D hDegree hDdegree)
      {ready with pc:=0} rfl hSetupValues.1 hSetupValues.2.1 hSetupValues.2.2.1
      hSetupValues.2.2.2.1 hSetupValues.2.2.2.2.1 (hSeparate.trans hBA) hSpan hSModel hDModel
  have hSameGcd:=(execute_halted_trace_unique _ _ _ _ _ _ hGRun hGBRun hGHalt hGBHalt).2
  have hGEmbed:=embedProgram_execute (beforeGcd radix)
    (NLAPolynomialFullGcdMonicRoot.monicGcdProgram power) [] .halt tg {ready with pc:=0} z hGRun
  have hGStart : relocateState (beforeGcd radix).length {ready with pc:=0}=ready := by
    rw [beforeGcd_length]
    rw [relocate_reset]
  rw [hGStart] at hGEmbed
  let final:=relocateState (beforeGcd radix).length z
  have hAll:=NLAScalarTrialSelector.execute_trans (inverseProgram radix power) (td+9) tg s ready final hPrefix hGEmbed
  have hHalt : Halted (inverseProgram radix power) final:=
    embedProgram_halt_target (beforeGcd radix) _ [] .halt z hGHalt
  have hFrameSetup:=hSetupValues.2.2.2.2.2.2.2.2.2
  have hFinalK : final.indices 32001=K := (hGIndices 32001 (by decide)).trans
    ((hFrameSetup 32001 (by decide)).trans hDK)
  have hFinalN : final.indices 32012=2^K := (hGIndices 32012 (by decide)).trans
    ((hFrameSetup 32012 (by decide)).trans hDN)
  have hFinalBits : final.indices 32010=b := (hGIndices 32010 (by decide)).trans
    ((hFrameSetup 32010 (by decide)).trans hDBits)
  have hUpperFinal : final.indices 18 ≤ NLAPolynomialFullGcdFrontierExecution.monicFront (2*m+1)
      (NLADyadicRecoveryPowerProgram.workspaceEnd radix m B) := by
    change z.indices 18 ≤ NLAPolynomialFullGcdFrontierExecution.monicFront (2*m+1) A
    rw [hSameGcd]
    simpa only [show (m+1)+m=2*m+1 from by omega] using hGBUpper
  refine ⟨td+9+tg,final,hAll,hHalt,hGCount,hGRow,hGBDegree,hGBWords,hInverse,hGEnd,
    hBA.trans hGAEnd,hFinalK,hFinalN,hFinalBits,?_,?_,?_,?_,hUpperFinal⟩
  · intro x hx
    have hx' : x<B ∨ z.indices 18≤x := by
      simpa only [final,relocateState] using hx
    have hAFinal : A≤z.indices 18:=hGAEnd
    have hg : x<A ∨ z.indices 18≤x := hx'.imp (fun h=>h.trans_le hBA) id
    have hd : x<B ∨ A≤x := hx'.imp id (fun h=>hAFinal.trans h)
    exact (hGMemory x hg).trans ((congrFun hReadyMemory x).trans (hDMemory x hd))
  · intro r hr hNotDepth hNotPower
    have h13 : r≠32013:=by intro h;subst r;simp [NLADyadicRecoveryPowerExecution.indexScratch] at hNotPower
    have h14 : r≠32014:=by intro h;subst r;simp [NLADyadicRecoveryPowerExecution.indexScratch] at hNotPower
    have hNotSetup : r∉[2000,2001,2002,2003,2004,32013,32014] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      omega
    exact (hGIndices r hr).trans ((hFrameSetup r hNotSetup).trans (hDIndices r (by omega) hNotDepth hNotPower))
  · intro r hr
    exact (hGReals r hr).trans ((congrFun hReadyReals r).trans (hDReals r (by omega)))
  · have hDClock' : (td:ℝ)≤(denominatorBudget radix m b:ℝ) := by exact_mod_cast hDClock
    unfold inverseBudget
    simpa only [Nat.cast_add,Nat.cast_ofNat] using
      add_le_add (add_le_add hDClock' (le_refl (9:ℝ))) hGClock

section compact
open NLABalancedRecoveryStageSequence NLABalancedRecoveryLaurentProgram
  NLABalancedRecoveryCompactInverseExecution
theorem compactInverseProgram_correct (radix power m b source B : ℕ)
    (hRadix : 2 ≤ radix) (hPower : 0<power) (hFixed : power=2) (hm : 2 ≤ m)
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
      (∀ r,70 ≤ r → final.registers r=s.registers r) ∧ (ticks:ℝ) ≤ compactBudget radix power m b ∧
      A ≤ NLAPolynomialFullGcdFrontierExecution.monicFront (2*m+1) (NLADyadicRecoveryPowerProgram.workspaceEnd radix m B) := by
  dsimp only
  let K:=recoveryDepth b m
  let D:=(1+X^(2^K))%S
  let T:=partialTransform 0 S D
  let Bpoly:=scaledPolynomial T.b (act T S D).1.leadingCoeff
  let q:=Bpoly%ₘS
  obtain ⟨ti,u,hIRun,hIHalt,hICount,hIRow,hIBDegree,hIBWords,hInverse,hIBEnd,hIFront,
    hIK,hIN,hIBits,hIMemory,hIIndices,hIReals,hIClock,hInverseUpper⟩:=
    NLABalancedRecoveryInverseFrontier.inverseProgram_correct radix power m b source B hRadix hPower hFixed hm S hS hDegree sigma hsigma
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
    hQWords,hSModel,hFinalK,hFinalN,hFinalBits,?_,?_,?_,?_,hInverseUpper⟩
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

end compact

section laurent
open NLABalancedRecoveryStageSequence NLABalancedRecoveryLaurentProgram
  NLABalancedRecoveryCompactInverseExecution NLABalancedRecoveryLaurentExecution
open scoped BigOperators
theorem laurentProgram_correct (radix power m b source B : ℕ)
    (hRadix : 2 ≤ radix) (hPower : 0<power) (hFixed : power=2) (hm : 2 ≤ m)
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
      (∀ r,70 ≤ r → final.registers r=s.registers r) ∧ (ticks:ℝ) ≤ laurentBudget radix power m b ∧
      A ≤ NLAPolynomialFullGcdFrontierExecution.monicFront (2*m+1) (NLADyadicRecoveryPowerProgram.workspaceEnd radix m B) := by
  dsimp only
  let K:=recoveryDepth b m
  let D:=(1+X^(2^K))%S
  let T:=partialTransform 0 S D
  let q:=(scaledPolynomial T.b (act T S D).1.leadingCoeff)%ₘS
  obtain ⟨ti,u,A,hIRun,hIHalt,hBA,hICount,hIOut,hIFront,hQDegree,hInverse,hQWords,hSModel,
    hIK,hIN,hIBits,hIMemory,hIIndices,hIReals,hIClock,hAUpper⟩:=
    NLABalancedRecoveryInverseFrontier.compactInverseProgram_correct radix power m b source B hRadix hPower hFixed hm S hS hDegree sigma hsigma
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
    hFinalBits,hMemory,?_,?_,?_,hAUpper⟩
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

end laurent

section accuracy
open NLABalancedRecoveryLaurentProgram NLABalancedRecoveryLaurentExecution
  NLABalancedRecoveryLaurentAccuracy NLABrentKungTraceFunctional
  NLABalancedCirclePowerWeight NLABalancedCircleRecoveryPrecision
open scoped BigOperators
theorem laurentProgram_with_accuracy (radix power m b source B : ℕ)
    (hRadix : 2 ≤ radix) (hPower : 0<power) (hFixed : power=2) (hm : 2 ≤ m)
    (S : ℂ[X]) (hS : S.Monic) (hDegree : S.natDegree=m) (sigma : ℝ) (hsigma : 0<sigma)
    (hGap : 1 ≤ (2:ℝ)^22*(m:ℝ)*sigma)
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
      (∀ roots : Fin m→ℂ,S=rootPolynomial roots → ∀ j < m,
        readComplex final.memory (final.indices 16) j=∑ i,weightedPower (roots i) (2^K) j) ∧
      (∀ roots : Fin m→ℂ,S=rootPolynomial roots → ∀ inside : Finset (Fin m),
        (∀ i∈inside,‖roots i‖ ≤ 1-sigma) → (∀ i : Fin m,i∉inside → 1+sigma ≤ ‖roots i‖) →
        ∀ j < m,‖readComplex final.memory (final.indices 16) j-
          ∑ i,if i∈inside then (roots i)^j else 0‖ ≤ ((1:ℝ)/2)^(recoveryBits b m)) ∧
      (∀ i < m+1,readComplex final.memory source i=S.coeff i) ∧
      final.indices 32001=K ∧ final.indices 32012=2^K ∧ final.indices 32010=b ∧
      (∀ x,x<B ∨ final.indices 17 ≤ x → final.memory x=s.memory x) ∧
      (∀ r,16020 ≤ r → r∉NLABalancedRecoveryDepthCalls.indexScratch →
        r∉NLADyadicRecoveryPowerExecution.indexScratch →
        r∉[32013,32004,32005,32006] → r∉[32007,32008,32013,32014,32015,32016,32017] →
        final.indices r=s.indices r) ∧
      (∀ r,70 ≤ r → final.registers r=s.registers r) ∧ (ticks:ℝ) ≤ laurentBudget radix power m b ∧
      A ≤ NLAPolynomialFullGcdFrontierExecution.monicFront (2*m+1) (NLADyadicRecoveryPowerProgram.workspaceEnd radix m B) := by
  dsimp only
  obtain ⟨ticks,final,A,he,hh,hBA,hCount,hOut,hEnd,hWeighted,hSModel,hK,hN,hBits',hMemory,hIndices,hReals,hClock,hAUpper⟩:=
    NLABalancedRecoveryInverseFrontier.laurentProgram_correct radix power m b source B hRadix hPower hFixed hm S hS hDegree sigma hsigma hRoots
      hSeparate s hpc hM hBits hSource hB hWords
  refine ⟨ticks,final,A,he,hh,hBA,hCount,hOut,hEnd,hWeighted,?_,hSModel,hK,hN,hBits',hMemory,hIndices,hReals,hClock,hAUpper⟩
  intro roots hFactor inside hInside hOutside j hj
  rw [hWeighted roots hFactor j hj]
  exact weighted_sum_accuracy b m hm roots inside sigma hsigma hGap hInside hOutside j hj

end accuracy

end NLABalancedRecoveryInverseFrontier
end
