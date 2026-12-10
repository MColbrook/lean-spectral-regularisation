module

public import SpectralRegularisation.Implementation.BalancedRecoveryInverseProgramWork
public import SpectralRegularisation.Implementation.BalancedRecoveryGcdRowWork
public import SpectralRegularisation.Implementation.BalancedCircleInverseResidueAlgebraWork

@[expose] public section

/-! Ordinary coefficient bits and S words -> an actually computed bounded
Bezout inverse of the dyadic denominator. The prescribed separation proves
coprimality; no inverse, gcd, depth, arena layout or trace is supplied.
The executed remainder/copy and Laurent stage are subsequent clients. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryInverseExecution
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAPolynomialHalfGcdAlgebra NLAComplexPolynomialScale
open NLABalancedRecoveryInverseProgram NLABalancedRecoveryGcdRow

def recoveryDepth (b m : ℕ) : ℕ :=
  Nat.clog 2 (m+8388608*m*(b+40*m+40+Nat.clog 2 (m+1)+Nat.clog 2 (2*m)+1))
def denominatorBudget (radix m b : ℕ) : ℕ :=
  3*Nat.clog 2 (m+1)+3*Nat.clog 2 (2*m)+3*recoveryDepth b m+43+
    NLADyadicRecoveryPowerProgram.rootClock radix m (recoveryDepth b m)
def inverseBudget (radix power m b : ℕ) : ℝ :=
  (denominatorBudget radix m b:ℝ)+9+NLAPolynomialFullGcdOuterRate.monicClockConstant power*
    ((Nat.clog 2 (4*m+3):ℝ)+1)^3*((4*m+2:ℕ):ℝ)^NLAPolynomialHalfGcdProductGrowth.exponent power

theorem relocate_reset (offset : ℕ) (s : MachineState) :
    relocateState offset {s with pc:=0}={s with pc:=offset} := by
  rfl
theorem inverseProgram_correct (radix power m b source B : ℕ)
    (hRadix : 2≤radix) (hPower : 0<power) (hm : 2≤m)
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
      (∀ r,70≤r → final.registers r=s.registers r) ∧ (ticks:ℝ) ≤ inverseBudget radix power m b := by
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
  refine ⟨td+9+tg,final,hAll,hHalt,hGCount,hGRow,hGBDegree,hGBWords,hInverse,hGEnd,
    hBA.trans hGAEnd,hFinalK,hFinalN,hFinalBits,?_,?_,?_,?_⟩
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

end NLABalancedRecoveryInverseExecution
end
