module

public import SpectralRegularisation.Implementation.SeedTriangularSubstitutionRowProductWork
public import SpectralRegularisation.Implementation.SeedTriangularSubstitutionRowFramesWork

@[expose] public section

/-! Complete actual fixed row kernel. The guarded divisor is the original
ordinary nu_j-T_ii word difference; no inverse or row-product input is supplied. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedTriangularSubstitutionRow
open DeterministicSpectralRegularisation NLASeedTriangularSubstitutionRowProgram
  NLASeedTriangularSubstitutionRowSetup NLASeedTriangularSubstitutionRowDot
  NLASeedTriangularSubstitutionRowProduct NLASeedTriangularSubstitutionRowFrames

structure Result (initial final : MachineState) : Prop extends CoreResult initial final where
  indices : ∀ i,StableIndex i → final.indices i=initial.indices i
  reals : ∀ i,26 ≤ i → final.registers i=initial.registers i

theorem rowProgram_correct (initial : MachineState) (hp : initial.pc=0)
    (hi : initial.indices 101101 < initial.indices 101000)
    (hj : initial.indices 101100 < initial.indices 101000)
    (hT : initial.indices 101001+2*(initial.indices 101000*initial.indices 101000) ≤ initial.indices 101003)
    (hV : initial.indices 101002+2*initial.indices 101000 ≤ initial.indices 101003)
    (hS : initial.indices 101003+2*(initial.indices 101000*initial.indices 101000) ≤ initial.indices 101004)
    (hz : divisor initial≠0) :
    ∃ final,execute rowProgram (18*initial.indices 101000+84) initial=some final ∧
      Halted rowProgram final ∧ final.pc=101 ∧ Result initial final := by
  obtain ⟨prepared,hePrefix,hpc,hPrepared⟩:=dot_denominator_execution initial hp hi hj hT hV hS
  obtain ⟨final,heTail,hh,hpcFinal,hCore⟩:=inverse_product_execution initial prepared hpc hPrepared hz
  have he:=NLAScalarTrialSelector.execute_trans rowProgram (18*initial.indices 101000+45) 39
    initial prepared final hePrefix heTail
  have heAll : execute rowProgram (18*initial.indices 101000+84) initial=some final := by
    simpa only [show 18*initial.indices 101000+45+39=18*initial.indices 101000+84 by omega] using he
  have hf:=execution_frames _ initial final heAll
  exact ⟨final,heAll,hh,hpcFinal.trans halt_address,⟨hCore,hf.1,hf.2⟩⟩

theorem Result.pc_transfer {initial final : MachineState} (h : Result initial final)
    (inputPC outputPC : ℕ) : Result {initial with pc:=inputPC} {final with pc:=outputPC} :=
  ⟨⟨h.entry,h.memory⟩,h.indices,h.reals⟩

theorem rowProgram_in_caller (before after : Program) (stop : Instruction)
    (initial : MachineState) (hp : initial.pc=before.length)
    (hi : initial.indices 101101 < initial.indices 101000)
    (hj : initial.indices 101100 < initial.indices 101000)
    (hT : initial.indices 101001+2*(initial.indices 101000*initial.indices 101000) ≤ initial.indices 101003)
    (hV : initial.indices 101002+2*initial.indices 101000 ≤ initial.indices 101003)
    (hS : initial.indices 101003+2*(initial.indices 101000*initial.indices 101000) ≤ initial.indices 101004)
    (hz : divisor initial≠0) :
    ∃ final,execute (embedProgram before rowProgram after stop)
      (18*initial.indices 101000+84) initial=some final ∧
      (embedProgram before rowProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+101 ∧ Result initial final := by
  obtain ⟨result,he,hh,hpc,hfinal⟩:=rowProgram_correct {initial with pc:=0} rfl hi hj hT hV hS hz
  have hstart : relocateState before.length {initial with pc:=0}=initial := by
    change {initial with pc:=before.length+0}=initial
    rw [Nat.add_zero,←hp]
  have hembed:=embedProgram_execute before rowProgram after stop
    (18*initial.indices 101000+84) {initial with pc:=0} result he
  rw [hstart] at hembed
  exact ⟨relocateState before.length result,hembed,embedProgram_halt_target before _ after stop result hh,
    congrArg (before.length+·) hpc,⟨⟨hfinal.entry,hfinal.memory⟩,hfinal.indices,hfinal.reals⟩⟩

end NLASeedTriangularSubstitutionRow
end
