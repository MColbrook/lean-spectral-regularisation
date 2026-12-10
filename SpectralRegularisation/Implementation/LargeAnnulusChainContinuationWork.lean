module

public import SpectralRegularisation.Implementation.LargeAnnulusChainProgramWork

@[expose] public section

/-! The actual continuation branch inside the fixed finite chain. The
counter, branch, coordinate copies, argument restoration and return are
charged; exhaustion uses3steps and continuation uses9steps. -/
noncomputable section
set_option autoImplicit false
namespace NLALargeAnnulusChainContinuation
open DeterministicSpectralRegularisation NLALargeAnnulusChainPreparation
  NLALargeAnnulusChainProgram NLAThreeShellCentreMachine

theorem continuation_call (radix : ℕ) (initial : MachineState)
    (hpc : initial.pc=address radix 3) (hZero : initial.indices 30024=0)
    (hOne : initial.indices 30025=1) (hRemaining : 0 < initial.indices 30030) :
    ∃ ticks final,execute (chainProgram radix) ticks initial=some final ∧ ticks≤9 ∧
      final.indices 30030=initial.indices 30030-1 ∧ final.memory=initial.memory ∧
      (∀ i,i≠0 → i≠1 → final.registers i=initial.registers i) ∧
      (∀ i,i∉[0,15,17,197,30030] → final.indices i=initial.indices i) ∧
      ((final.indices 30030=0 ∧ final.pc=address radix 4 ∧ final.registers=initial.registers) ∨
       (0<final.indices 30030 ∧ final.pc=address radix 2 ∧
         final.indices 0=initial.indices 30000 ∧ final.indices 15=initial.indices 30001 ∧
         final.indices 17=initial.indices 30002 ∧ final.indices 197=initial.indices 30003 ∧
         (⟨final.registers 0,final.registers 1⟩ : ℂ)=outputCentre initial)) := by
  by_cases hLast : initial.indices 30030=1
  · obtain ⟨hRun,hHalt,hCount,hRegisters,hMemory⟩:=continuation_finished
      {initial with pc:=0} rfl hZero hOne hLast
    let middle:=finished {initial with pc:=0}
    have hCall:=execute_call radix 3 continuationProgram (by decide) rfl
      initial middle hpc 2 hRun hHalt
    have hZeroMiddle : middle.indices 30024=0 := by
      simpa only [middle,finished,Function.update_of_ne (by decide : 30024≠30030)] using hZero
    have hReturn:=returned_continuation radix middle hZeroMiddle
    refine ⟨3,returned radix 3 middle,hCall,by decide,?_,rfl,?_,?_,Or.inl ?_⟩
    · change initial.indices 30030-initial.indices 30025=initial.indices 30030-1
      rw [hOne]
    · intro i hi0 hi1
      rfl
    · intro i hi
      have hNe : i≠30030 := by
        intro hEq
        subst i
        simp at hi
      change middle.indices i=initial.indices i
      exact finished_index_frame {initial with pc:=0} i hNe
    · refine ⟨hCount,?_,rfl⟩
      simpa only [show middle.indices 30030=0 from hCount,ite_true] using hReturn.1
  · have hMore : 1 < initial.indices 30030:=by omega
    obtain ⟨hRun,hHalt⟩:=continuation_repeated {initial with pc:=0} rfl hZero hOne hMore
    let middle:=repeated {initial with pc:=0}
    have hCall:=execute_call radix 3 continuationProgram (by decide) rfl
      initial middle hpc 8 hRun hHalt
    have hValues:=repeated_values {initial with pc:=0} hZero hOne
    have hPositive : 0<middle.indices 30030 := by
      change 0<(repeated {initial with pc:=0}).indices 30030
      rw [hValues.1]
      change 0 < initial.indices 30030-1
      omega
    have hZeroMiddle : middle.indices 30024=0 := by
      have hFrame:=repeated_index_frame {initial with pc:=0} 30024 (by decide)
      exact hFrame.trans hZero
    have hReturn:=returned_continuation radix middle hZeroMiddle
    refine ⟨9,returned radix 3 middle,hCall,by decide,hValues.1,rfl,?_,?_,Or.inr ?_⟩
    · intro i hi0 hi1
      exact repeated_real_frame {initial with pc:=0} i hi0 hi1
    · intro i hi
      exact repeated_index_frame {initial with pc:=0} i hi
    · have hNe : middle.indices 30030≠0:=Nat.ne_of_gt hPositive
      refine ⟨hPositive,by simpa only [if_neg hNe] using hReturn.1,
        hValues.2.1,hValues.2.2.1,hValues.2.2.2.1,hValues.2.2.2.2.1,?_⟩
      exact hValues.2.2.2.2.2.1

end NLALargeAnnulusChainContinuation
end
