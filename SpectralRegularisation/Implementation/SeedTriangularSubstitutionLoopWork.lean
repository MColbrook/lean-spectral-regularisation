module

public import SpectralRegularisation.Implementation.SeedTriangularSubstitutionEntryWork
public import SpectralRegularisation.Implementation.SeedTriangularSubstitutionColumnsWork

@[expose] public section

/-! Complete descending row and ascending column execution of the actual
ordinary substitution program, with a cubic charged clock. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedTriangularSubstitutionLoop
open DeterministicSpectralRegularisation NLAComplexSelectionMemory
  NLASeedTriangularSubstitutionProgram NLASeedTriangularSubstitutionState
  NLASeedTriangularSubstitutionLoopState NLASeedTriangularSubstitutionEntry
  NLASeedTriangularSubstitutionColumns

theorem inner_loop (n matrix values basis scratch j : ℕ) (initial : MachineState)
    (hj : j < n)
    (hT : matrix+2*(n*n) ≤ basis) (hV : values+2*n ≤ basis) (hS : basis+2*(n*n) ≤ scratch)
    (hDiv : ∀ r c : Fin n,r < c →
      word initial.memory values c.val-word initial.memory matrix (r.val*n+r.val)≠0) :
    ∀ i,i ≤ j → ∀ s : MachineState,InnerInvariant n matrix values basis scratch j i initial s →
      ∃ final,execute substitutionProgram ((18*n+88)*i+1) s=some final ∧
        final.pc=address 8 ∧
        InnerInvariant n matrix values basis scratch j 0 initial {final with pc:=address 5} := by
  intro i
  induction i with
  | zero=>
    intro hi s h
    have he:=guard_execution 5 101090 101101 (address 6) (address 8) (by decide) rfl s h.pc
    have hlt : ¬s.indices 101090 < s.indices 101101 := by rw [h.zero,h.row];omega
    simp only [if_neg hlt] at he
    exact ⟨{s with pc:=address 8},he,rfl,h.pc_reset⟩
  | succ i ih=>
    intro hi s h
    obtain ⟨mid,heStep,hMid⟩:=entry_correct n matrix values basis scratch j i initial s h
      (by omega) hj hT hV hS hDiv
    obtain ⟨final,heRest,hpc,hFinal⟩:=ih (by omega) mid hMid
    have he:=NLAScalarTrialSelector.execute_trans substitutionProgram (18*n+88) ((18*n+88)*i+1)
      s mid final heStep heRest
    refine ⟨final,?_,hpc,hFinal⟩
    simpa only [show (18*n+88)+((18*n+88)*i+1)=(18*n+88)*(i+1)+1 by ring] using he

theorem outer_loop (n matrix values basis scratch : ℕ) (initial : MachineState)
    (hT : matrix+2*(n*n) ≤ basis) (hV : values+2*n ≤ basis) (hS : basis+2*(n*n) ≤ scratch)
    (hDiv : ∀ r c : Fin n,r < c →
      word initial.memory values c.val-word initial.memory matrix (r.val*n+r.val)≠0) :
    ∀ remaining j (s : MachineState),j+remaining=n →
      OuterInvariant n matrix values basis scratch j initial s →
      ∃ ticks final,execute substitutionProgram ticks s=some final ∧ Halted substitutionProgram final ∧
        final.pc=address 9 ∧ OuterInvariant n matrix values basis scratch n initial {final with pc:=address 2} ∧
        ticks ≤ (n*(18*n+88)+16)*remaining+1 := by
  intro remaining
  induction remaining with
  | zero=>
    intro j s hsum h
    have hj : j=n := by omega
    have he:=guard_execution 2 101100 101000 (address 3) (address 9) (by decide) rfl s h.pc
    have hlt : ¬s.indices 101100 < s.indices 101000 := by rw [h.column,h.count];omega
    simp only [if_neg hlt] at he
    exact ⟨1,{s with pc:=address 9},he,program_halted _ rfl,rfl,by simpa only [hj] using h.pc_reset,by omega⟩
  | succ remaining ih=>
    intro j s hsum h
    have hj : j < n := by omega
    obtain ⟨started,heStart,hStarted⟩:=column_start n matrix values basis scratch j initial s h hj
    obtain ⟨advanced,heInner,hpc,hInner⟩:=inner_loop n matrix values basis scratch j initial hj hT hV hS hDiv
      j le_rfl started hStarted
    obtain ⟨next,heAdvance,hNext⟩:=column_advance n matrix values basis scratch j initial advanced hInner hpc
    obtain ⟨rest,final,heRest,hh,hpcFinal,hFinal,hRestClock⟩:=ih (j+1) next (by omega) hNext
    have he1:=NLAScalarTrialSelector.execute_trans substitutionProgram 13 ((18*n+88)*j+1) s started advanced heStart heInner
    have he2:=NLAScalarTrialSelector.execute_trans substitutionProgram _ 2 s advanced next he1 heAdvance
    have heAll:=NLAScalarTrialSelector.execute_trans substitutionProgram _ rest s next final he2 heRest
    refine ⟨13+((18*n+88)*j+1)+2+rest,final,heAll,hh,hpcFinal,hFinal,?_⟩
    have hmul:=Nat.mul_le_mul_left (18*n+88) (show j ≤ n by omega)
    nlinarith

theorem cubic_clock (n : ℕ) :
    8*(n*n)+15+(n*(18*n+88)+16)*n+1 ≤ 200*(n+1)^3 := by
  ring_nf
  omega

end NLASeedTriangularSubstitutionLoop
end
