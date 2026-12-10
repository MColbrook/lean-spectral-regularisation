module

/- Complete ordinary148-entry high-derivative preparation. All three child
   traces and every setup/return are derived. The input is the original monic
   polynomial table and derivative order, never an extracted derivative. -/
public import SpectralRegularisation.Implementation.HighDerivativeFramesWork
public import SpectralRegularisation.Implementation.HighDerivativeNormalizationWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace NLAHighDerivativeExecution
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLAHighDerivativeProgram NLAHighDerivativeSetup NLAHighDerivativeFrames
  NLAHighDerivativeAlgebra NLAHighDerivativeDomain NLAHighDerivativeNormalization

theorem derivativeProgram_correct (m l source arena : ℕ) (hl : l ≤ m) (p : ℂ[X])
    (hMonic : p.Monic) (hDegree : p.natDegree=m)
    (hDisk : ∀ z : ℂ, p.IsRoot z → ‖z‖ ≤ 1)
    (hSeparate : source+2*(m+1) ≤ arena)
    (initial : MachineState) (hpc : initial.pc=0) (hCount : initial.indices 0=m+1)
    (hOrder : initial.indices 1=l) (hSource : initial.indices 15=source) (hArena : initial.indices 17=arena)
    (hWords : ∀ i < m+1, readComplex initial.memory source i=p.coeff i) :
    ∃ ticks final, execute derivativeProgram ticks initial=some final ∧ Halted derivativeProgram final ∧
      final.pc=address 7 ∧ ticks ≤ clock m l ∧
      final.indices 0=m-l+1 ∧ final.indices 1=m-l ∧
      final.indices 15=outputBase m arena ∧ final.indices 17=workspaceEnd m arena ∧
      (normalizedDerivative p l).Monic ∧ (normalizedDerivative p l).natDegree=m-l ∧
      (∀ z : ℂ, (normalizedDerivative p l).IsRoot z → ‖z‖ ≤ 1) ∧
      (∀ i < m-l+1, readComplex final.memory (outputBase m arena) i=(normalizedDerivative p l).coeff i) ∧
      (∀ i < m+1, readComplex final.memory source i=p.coeff i) ∧
      (∀ x, x<arena ∨ workspaceEnd m arena ≤ x → final.memory x=initial.memory x) ∧
      (∀ i, 4320 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i, 12 ≤ i → final.registers i=initial.registers i) := by
  let N := m+1
  let D := m-l+1
  let O := outputBase m arena
  have hD : N-l=D := by dsimp [N,D];omega
  have hDN : D ≤ N := by dsimp [N,D];omega
  let s0 := cacheReady initial
  have he0 : execute derivativeProgram 19 initial=some s0 :=
    cache_call initial (by simpa [address,blockLengths] using hpc)
  have hc0 : Caches N l source arena s0 := cache_values N l source arena initial hCount hOrder hSource hArena
  obtain ⟨hN0,hSource0,hF0,hG0⟩ := cache_arguments N source arena initial hCount hSource hArena
  have hWords0 : ∀ i < N, readComplex s0.memory source i=p.coeff i := by
    simpa only [s0,cache_memory] using hWords
  obtain ⟨ts,scaled,hScale,hScaleHalt,hScalePc,hScaleClock,hScaleCount,hScaleF,hScaleG,
      hWeighted,hExponential,hOriginal,hScaleMemory,hScaleIndices,hScaleRegisters⟩ :=
    NLATaylorScalingProgram.scalingProgram_polynomial_correct m source arena (arena+2*N) p
      (NLATaylorScalingMachine.center s0) hSeparate le_rfl {s0 with pc:=0} rfl hN0 hSource0 hF0 hG0 rfl hWords0
  let s1 := returned 1 scaled
  have he1 : execute derivativeProgram (ts+1) s0=some s1 :=
    execute_call 1 NLATaylorScalingMachine.scalingProgram (by decide) rfl s0 scaled rfl ts hScale hScaleHalt
  have hc1 : Caches N l source arena s1 := hc0.transfer N l source arena (by
    intro i hi;exact hScaleIndices i (by omega))
  let s2 := prepared 2 descaleAssignments s1
  have he2 : execute derivativeProgram 4 s1=some s2 := setup_call 2 descaleAssignments (by decide) rfl s1 rfl
  have hc2 : Caches N l source arena s2 :=
    NLAHighDerivativeFrames.Caches.prepared N l source arena 2 descaleAssignments s1 hc1 descale_destinations
  obtain ⟨hN2,hSource2,hOutput2⟩ := descale_arguments N l source arena s1 hc1
  have hWords2 : ∀ i < D, readComplex s2.memory arena i=(NLATaylorConvolutionAlgebra.weightedReverse m p).coeff i := by
    intro i hi
    change readComplex (prepared 2 descaleAssignments s1).memory arena i=_
    rw [prepared_memory]
    exact hWeighted i (hi.trans_le hDN)
  have hSepExtract : arena+2*D ≤ O := by dsimp [O,outputBase,N,D] at *;omega
  obtain ⟨td,extracted,hExtract,hExtractHalt,hExtractPc,hExtractClock,hExtractCount,
      hDerivative,hExtractMemory,hExtractIndices,hExtractRegisters⟩ :=
    descaleProgram_derivative_correct m l arena O hl p (Or.inl hSepExtract) {s2 with pc:=0} rfl
      (hN2.trans hD) hSource2 hOutput2 hWords2
  let s3 := returned 3 extracted
  have he3 : execute derivativeProgram (td+1) s2=some s3 :=
    execute_call 3 NLATaylorDescaleMachine.descaleProgram (by decide) rfl s2 extracted rfl td hExtract hExtractHalt
  have hc3 : Caches N l source arena s3 := hc2.transfer N l source arena (by
    intro i hi;exact hExtractIndices i (by omega))
  let s4 := prepared 4 normalizationAssignments s3
  have he4 : execute derivativeProgram 3 s3=some s4 := setup_call 4 normalizationAssignments (by decide) rfl s3 rfl
  have hc4 : Caches N l source arena s4 :=
    NLAHighDerivativeFrames.Caches.prepared N l source arena 4 normalizationAssignments s3 hc3 normalization_destinations
  obtain ⟨hN4,hBase4⟩ := normalization_arguments N l source arena s3 hc3
  have hWords4 : ∀ i < D, readComplex s4.memory O i=(derivative^[l] p).coeff i := by
    intro i hi
    change readComplex (prepared 4 normalizationAssignments s3).memory O i=_
    rw [prepared_memory]
    exact hDerivative i hi
  obtain ⟨tn,normalized,hNormalize,hNormalizeHalt,hNormalizePc,hNormalizeClock,hNormalizeCount,
      hNormalizeDegree,hNormalizeLength,hOutputMonic,hOutputDegree,hOutputDisk,hOutputWords,
      hNormalizeMemory,hNormalizeIndices,hNormalizeRegisters⟩ :=
    normalizationProgram_derivative_correct m l O hl p hMonic hDegree hDisk {s4 with pc:=0} rfl
      (hN4.trans hD) hBase4 hWords4
  let s5 := returned 5 normalized
  have he5 : execute derivativeProgram (tn+1) s4=some s5 :=
    execute_call 5 NLAPolynomialNormalization.normalizationProgram (by decide) rfl s4 normalized rfl tn hNormalize hNormalizeHalt
  have hc5 : Caches N l source arena s5 := hc4.transfer N l source arena (by
    intro i hi;exact hNormalizeIndices i (by omega) (by omega))
  let final := prepared 6 returnAssignments s5
  have he6 : execute derivativeProgram 5 s5=some final := setup_call 6 returnAssignments (by decide) rfl s5 rfl
  obtain ⟨hN6,hBase6,hEnd6,hDegree6⟩ := return_arguments N l source arena s5 hc5
  have hFull : execute derivativeProgram (19+((ts+1)+(4+((td+1)+(3+((tn+1)+5)))))) initial=some final := by
    rw [execute_add,he0,Option.bind_some,execute_add,he1,Option.bind_some,execute_add,he2,Option.bind_some,
      execute_add,he3,Option.bind_some,execute_add,he4,Option.bind_some,execute_add,he5,Option.bind_some]
    exact he6
  have hExtractGlobal : ∀ x, x<arena ∨ workspaceEnd m arena ≤ x → extracted.memory x=s2.memory x := by
    apply frame_of_subinterval s2.memory extracted.memory arena (workspaceEnd m arena) O (O+2*D)
    · dsimp [O,outputBase];omega
    · dsimp [O,outputBase,workspaceEnd,N,D] at *;omega
    · exact hExtractMemory
  have hNormalizeGlobal : ∀ x, x<arena ∨ workspaceEnd m arena ≤ x → normalized.memory x=s4.memory x := by
    apply frame_of_subinterval s4.memory normalized.memory arena (workspaceEnd m arena) O (O+2*D)
    · dsimp [O,outputBase];omega
    · dsimp [O,outputBase,workspaceEnd,N,D] at *;omega
    · exact hNormalizeMemory
  have hScaleGlobal : ∀ x, x<arena ∨ workspaceEnd m arena ≤ x → scaled.memory x=s0.memory x := by
    intro x hx
    apply hScaleMemory
    · rcases hx with hx|hx
      · exact Or.inl hx
      · exact Or.inr (by dsimp [workspaceEnd,N] at *;omega)
    · rcases hx with hx|hx
      · exact Or.inl (by omega)
      · exact Or.inr (by dsimp [workspaceEnd,N] at *;omega)
  have hMemory : ∀ x, x<arena ∨ workspaceEnd m arena ≤ x → final.memory x=initial.memory x := by
    intro x hx
    change (prepared 6 returnAssignments s5).memory x=initial.memory x
    rw [prepared_memory]
    change normalized.memory x=initial.memory x
    rw [hNormalizeGlobal x hx]
    change (prepared 4 normalizationAssignments s3).memory x=initial.memory x
    rw [prepared_memory]
    change extracted.memory x=initial.memory x
    rw [hExtractGlobal x hx]
    change (prepared 2 descaleAssignments s1).memory x=initial.memory x
    rw [prepared_memory]
    change scaled.memory x=initial.memory x
    exact (hScaleGlobal x hx).trans (congrFun (cache_memory initial) x)
  refine ⟨19+((ts+1)+(4+((td+1)+(3+((tn+1)+5))))),final,hFull,
    program_halted final rfl,rfl,?_,hN6.trans hD,?_,hBase6,hEnd6,
    hOutputMonic,hOutputDegree,hOutputDisk,?_,?_,hMemory,?_,?_⟩
  · dsimp [clock,D] at *
    omega
  · exact hDegree6.trans (by dsimp [N];omega)
  · intro i hi
    change readComplex (prepared 6 returnAssignments s5).memory O i=_
    rw [prepared_memory]
    exact hOutputWords i hi
  · intro i hi
    exact (low_coefficients N source arena initial.memory final.memory hSeparate
      (fun x hx => hMemory x (Or.inl hx)) i hi).trans (hWords i hi)
  · intro i hi
    have hR := prepared_high 6 returnAssignments s5 return_destinations i (by omega)
    have hNP := prepared_high 4 normalizationAssignments s3 normalization_destinations i (by omega)
    have hEP := prepared_high 2 descaleAssignments s1 descale_destinations i (by omega)
    exact hR.trans ((hNormalizeIndices i (by omega) (by omega)).trans
      (hNP.trans ((hExtractIndices i (by omega)).trans
      (hEP.trans ((hScaleIndices i (by omega)).trans (cache_high_indices initial i hi))))))
  · intro i hi
    have hR := congrFun (prepared_registers 6 returnAssignments s5) i
    have hNP := congrFun (prepared_registers 4 normalizationAssignments s3) i
    have hEP := congrFun (prepared_registers 2 descaleAssignments s1) i
    exact hR.trans ((hNormalizeRegisters i (by omega)).trans
      (hNP.trans ((hExtractRegisters i (by omega)).trans
      (hEP.trans ((hScaleRegisters i (by omega)).trans (cache_high_registers initial i (by omega)))))))

end NLAHighDerivativeExecution
end
