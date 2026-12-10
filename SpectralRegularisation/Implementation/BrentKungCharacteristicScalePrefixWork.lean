module

public import SpectralRegularisation.Implementation.BrentKungCharacteristicScalarSetupWork

@[expose] public section

noncomputable section
set_option maxRecDepth 8192
namespace NLABrentKungCharacteristicScalePrefix
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAExternalUniformMatrixBackend
  NLABrentKungCharacteristicProgram NLABrentKungCharacteristicSetup NLABrentKungCharacteristicArguments
  NLABrentKungCharacteristicScalarSetup

theorem scalar_prefix (backend : UniformBackend) (radix e source mbase B : ℕ)
    (initial : MachineState) (hpc : initial.pc=address backend radix 4)
    (hCache : Cache backend radix e source mbase B initial) :
    ∃ final,execute (characteristicProgram backend radix) 7 initial=some final ∧
      final.pc=address backend radix 6 ∧ Cache backend radix e source mbase B final ∧
      final.indices 15=integratedBase backend radix e B ∧ final.indices 16=e+1 ∧
      leadingValue final=(-1:ℂ) ∧ final.memory=initial.memory ∧
      (∀ r,12000≤r → final.indices r=initial.indices r) ∧
      (∀ r,32≤r → final.registers r=initial.registers r) := by
  let args := prepared backend radix 4 5 scaleAssignments initial
  have hArgs : execute (characteristicProgram backend radix) 4 initial=some args :=
    setup_execution backend radix 4 5 scaleAssignments (by decide) rfl initial hpc
  obtain ⟨h15,h16⟩ := scale_values backend radix e source mbase B initial hCache
  let literals := scalarReady {args with pc:=0}
  let final := callResult backend radix 5 6 literals
  have hLiterals : execute (characteristicProgram backend radix) 3 args=some final :=
    execute_call backend radix 5 6 scaleLiterals (by decide) rfl args literals rfl 2
      (scalar_setup_execute {args with pc:=0} rfl) (scalar_setup_halted {args with pc:=0})
  have hFull : execute (characteristicProgram backend radix) 7 initial=some final := by
    rw [show 7=4+3 by decide,execute_add,hArgs,Option.bind_some,hLiterals]
  have hCallIndices (b next : ℕ) (s : MachineState) :
      (callResult backend radix b next s).indices=s.indices := rfl
  have hCallMemory (b next : ℕ) (s : MachineState) :
      (callResult backend radix b next s).memory=s.memory := rfl
  have hCallRegisters (b next : ℕ) (s : MachineState) :
      (callResult backend radix b next s).registers=s.registers := rfl
  have hIndices : final.indices=args.indices :=
    (hCallIndices 5 6 literals).trans (scalar_setup_frames {args with pc:=0}).2.1
  have hMemory : final.memory=initial.memory :=
    (hCallMemory 5 6 literals).trans ((scalar_setup_frames {args with pc:=0}).1.trans
      (prepared_memory backend radix 4 5 scaleAssignments initial))
  have hRegisters : final.registers=literals.registers := hCallRegisters 5 6 literals
  have hHigh (r : ℕ) (hr : 12000≤r) : final.indices r=initial.indices r := by
    rw [hIndices]
    exact prepared_index backend radix 4 5 r scaleAssignments initial
      (by simp [scaleAssignments,NLANaturalIndexCode.destination];omega)
  refine ⟨final,hFull,rfl,hCache.transfer backend radix e source mbase B hHigh,
    (congrFun hIndices 15).trans h15,(congrFun hIndices 16).trans h16,?_,hMemory,hHigh,?_⟩
  · unfold leadingValue
    rw [hRegisters]
    exact scalar_setup_value {args with pc:=0}
  · intro r hr
    rw [hRegisters]
    exact ((scalar_setup_frames {args with pc:=0}).2.2 r hr).trans
      (congrFun (prepared_registers backend radix 4 5 scaleAssignments initial) r)

end NLABrentKungCharacteristicScalePrefix
