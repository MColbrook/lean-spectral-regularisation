module

/- Complete charged execution of the fixed precision code; no power, log,
   threshold, initialized metadata or execution witness is a runtime input. -/
public import SpectralRegularisation.Implementation.RootPrecisionSetupWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootPrecisionExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootPrecisionProgram NLARootPrecisionSetup
  NLARootRadiusEndpoints

theorem precisionProgram_correct (m d scale b : ℕ) (hScale : 0<scale)
    (initial : MachineState) (hpc : initial.pc=0) (hM : initial.indices 4400=m)
    (hD : initial.indices 4404=d) (hS : initial.indices 4405=scale) (hB : initial.indices 4500=b) :
    ∃ ticks final,execute precisionProgram ticks initial=some final ∧ Halted precisionProgram final ∧
      final.pc=address 7 ∧ ticks ≤ 13*Nat.clog 2 (precisionB m b+4)+3*Nat.clog 2 (ceilInput d scale)+46 ∧
      final.indices 197=precisionB m b ∧ final.indices 4501=childExponent m d scale b ∧
      final.indices 0=d+1 ∧ final.indices 1=d ∧
      final.registers 0=threshold (precisionB m b) ∧ final.registers 250=threshold (precisionB m b) ∧
      final.registers 251=threshold (precisionB m b)/(100*(scale:ℝ)) ∧
      final.memory=initial.memory ∧ (∀ i∈[15,17],final.indices i=initial.indices i) ∧
      (∀ i, 4520 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i, 252 ≤ i → final.registers i=initial.registers i) := by
  let s0 := prepared 0 initialAssignments initial
  have he0 : execute precisionProgram 12 initial=some s0 :=
    setup_call 0 initialAssignments (by decide) rfl initial (by simpa [address,blockLengths] using hpc)
  obtain ⟨hc0,hQ0⟩ := initial_values m d scale b initial hM hD hS hB
  let s1 := powerReady s0
  have he1 : execute precisionProgram 3 s0=some s1 := power_input_call s0 rfl
  obtain ⟨tp,powered,hPow,hPowHalt,hPowPc,hPowClock,hPower,hQ,hFuel,hReal0,hReal1,hPowMemory,hPowIndices,hPowRegisters⟩ :=
    NLAScalarIntegerPower.powerProgram_correct (precisionB m b+3) {s1 with pc:=0} rfl (by
      change (s0.indices 4502:ℝ)=(precisionB m b+3:ℕ)
      exact_mod_cast hc0.powerExponent)
  let s2 := returned 2 powered
  have he2 : execute precisionProgram (tp+1) s1=some s2 :=
    execute_call 2 NLAScalarIntegerPower.powerProgram (by decide) rfl s1 powered rfl tp hPow hPowHalt
  have hc2 : Cache m d scale b s2 := hc0.transfer m d scale b (by
    intro i hi;exact hPowIndices i (by omega))
  have hEta : s2.registers 4=threshold (precisionB m b) := by
    simpa [s2,returned,s1,powerReady,threshold] using hPower
  have hQ2 : s2.indices 105=ceilInput d scale := (hPowIndices 105 (by decide)).trans hQ0
  let s3 := saved s2
  have he3 : execute precisionProgram 2 s2=some s3 := save_eta_call s2 rfl
  obtain ⟨logged,hLog,hLogHalt,hLogPc,hK,hPowK,hQLower,hKPositive,hKUpper,hLeast,hQKept,hLogMemory,hLogRegisters,hLogIndices⟩ :=
    NLANaturalCeilLog.ceilLogProgram_correct (ceilInput d scale) {s3 with pc:=0} rfl hQ2
  let s4 := returned 4 logged
  have he4 : execute precisionProgram (3*Nat.clog 2 (ceilInput d scale)+5+1) s3=some s4 :=
    execute_call 4 NLANaturalCeilLog.ceilLogProgram (by decide) rfl s3 logged rfl _ hLog hLogHalt
  have hc4 : Cache m d scale b s4 := hc2.transfer m d scale b (by
    intro i hi;exact hLogIndices i (by omega) (by omega) (by omega) (by omega))
  let s5 := prepared 5 finalAssignments s4
  have he5 : execute precisionProgram 6 s4=some s5 := setup_call 5 finalAssignments (by decide) rfl s4 rfl
  obtain ⟨hBOut,hChild,hN,hDegree,hScaleOut⟩ := final_values m d scale b (Nat.clog 2 (ceilInput d scale)) s4 hc4 hK
  let final := fieldResult s5
  have he6 : execute precisionProgram 6 s5=some final := final_field_call s5 rfl (by rw [hScaleOut];omega)
  have hFull : execute precisionProgram (12+(3+((tp+1)+(2+((3*Nat.clog 2 (ceilInput d scale)+5+1)+(6+6)))))) initial=some final := by
    rw [execute_add,he0,Option.bind_some,execute_add,he1,Option.bind_some,execute_add,he2,Option.bind_some,
      execute_add,he3,Option.bind_some,execute_add,he4,Option.bind_some,execute_add,he5,Option.bind_some]
    exact he6
  have hEta5 : s5.registers 250=threshold (precisionB m b) := by
    change (prepared 5 finalAssignments s4).registers 250=_
    rw [prepared_registers]
    change logged.registers 250=_
    rw [hLogRegisters]
    exact hEta
  have hPowClock' : tp ≤ 13*Nat.clog 2 (precisionB m b+4)+10 := by
    simpa only [show precisionB m b+3+1=precisionB m b+4 by omega] using hPowClock
  refine ⟨_,final,hFull,program_halted final rfl,rfl,by omega,hBOut,hChild,hN,hDegree,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [final,fieldResult] using hEta5
  · simpa [final,fieldResult] using hEta5
  · change s5.registers 250/((s5.indices 4405:ℝ)*100)=_
    rw [hEta5,hScaleOut,mul_comm]
  · exact hLogMemory.trans (hPowMemory.trans (prepared_memory 0 initialAssignments initial))
  · intro i hi
    have h0 : ∀ j∈[15,17], ∀ a∈initialAssignments,j≠destination a := by decide
    have h5 : ∀ j∈[15,17], ∀ a∈finalAssignments,j≠destination a := by decide
    have hSmall : i < 100 ∧ 5 ≤ i := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      omega
    exact (prepared_index 5 finalAssignments s4 i (h5 i hi)).trans
      ((hLogIndices i (by omega) (by omega) (by omega) (by omega)).trans
      ((hPowIndices i hSmall.2).trans (prepared_index 0 initialAssignments initial i (h0 i hi))))
  · intro i hi
    have h0 : ∀ a∈initialAssignments,destination a<4520 := by decide
    have h5 : ∀ a∈finalAssignments,destination a<4520 := by decide
    exact (prepared_index 5 finalAssignments s4 i (by intro a ha;have h:=h5 a ha;omega)).trans
      ((hLogIndices i (by omega) (by omega) (by omega) (by omega)).trans
      ((hPowIndices i (by omega)).trans
      (prepared_index 0 initialAssignments initial i (by intro a ha;have h:=h0 a ha;omega))))
  · intro i hi
    have hField : final.registers i=s5.registers i := by
      simp [final,fieldResult,Function.update_of_ne (by omega : i≠0),Function.update_of_ne (by omega : i≠251),
        Function.update_of_ne (by omega : i≠8),Function.update_of_ne (by omega : i≠7)]
    rw [hField]
    change (prepared 5 finalAssignments s4).registers i=initial.registers i
    rw [prepared_registers]
    change logged.registers i=initial.registers i
    rw [hLogRegisters]
    change Function.update s2.registers 250 (s2.registers 4) i=initial.registers i
    rw [Function.update_of_ne (by omega : i≠250)]
    exact (hPowRegisters i (by omega)).trans (by
      simp [s1,powerReady,Function.update_of_ne (by omega : i≠5),Function.update_of_ne (by omega : i≠0),
        s0,prepared_registers])

end NLARootPrecisionExecution
end
