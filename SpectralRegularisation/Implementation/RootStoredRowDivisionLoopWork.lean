module

public import SpectralRegularisation.Implementation.RootStoredRowDivisionRowWork
public import SpectralRegularisation.Implementation.RootStoredRowDivisionPrefixWork

@[expose] public section

/-! The actual counted row loop derives each scalar guard from its
unchanged original factor word. Every test, increment and kernel call
is part of the produced trace, including empty dimensions. -/
noncomputable section
set_option autoImplicit false
namespace NLARootStoredRowDivision
open DeterministicSpectralRegularisation NLALocalIterationMixedMomentLoopCode

theorem loop_correct (rows cols source factors : ℕ) (initial s : MachineState)
    (hpc : s.pc=0) (hc : Cache rows cols source factors 0 s)
    (hp : Prefix rows cols source factors 0 initial s)
    (hs : factors+2*rows ≤ source)
    (hPositive : ∀ i : Fin rows,0 < initial.memory (factors+2*i.val)) :
    ∃ ticks final,execute loopProgram ticks s=some final ∧ Halted loopProgram final ∧
      ticks ≤ rows*(18*cols+19)+1 ∧ Cache rows cols source factors rows final ∧
      Prefix rows cols source factors rows initial final := by
  let Inv : ℕ → MachineState → Prop:=fun j u=>
    Cache rows cols source factors j u ∧ Prefix rows cols source factors j initial u
  have hBody : ∀ (j : ℕ) (u : MachineState),j < rows → u.pc=0 → u.indices 123010=j →
      u.indices 123000=rows → u.indices 123091=1 → Inv j u →
      ∃ ticks next,execute loopProgram ticks {u with pc:=1}=some next ∧ ticks ≤ 18*cols+17 ∧
        loopProgram[next.pc]?=some (.indexAdd 123010 123010 123091 0) ∧
        next.indices 123010=j ∧ next.indices 123000=rows ∧ next.indices 123091=1 ∧
        Inv (j+1) (countedLoopBump next 123010 123091 0) := by
    intro j u hj _ hJ _ _ hInv
    obtain ⟨hCache,hPrefix⟩:=hInv
    have hCache0 : Cache rows cols source factors j {u with pc:=0} := by exact {hCache with}
    have hGuard : 0 < u.memory (factors+2*j) := by
      rw [hPrefix.memory (factors+2*j) (Or.inl (by omega))]
      exact hPositive ⟨j,hj⟩
    obtain ⟨ticks,raw,he,hh,hBound,hr⟩:=row_correct rows cols source factors j
      {u with pc:=0} rfl hCache0 hGuard
    let next:=relocateState 1 raw
    obtain ⟨heB,hFetch⟩:=kernel_execute 123010 123000 123091 rowProgram {u with pc:=1} raw rfl ticks he hh
    have hR : RowResult cols source factors j u next := by exact {hr with}
    have hCacheNext:=Cache.transfer hCache hR.protected_indices
    have hPrefixNext:=prefix_after_row hPrefix hj hs hR
    refine ⟨ticks,next,heB,hBound,hFetch,?_,hCacheNext.rows_eq,hCacheNext.one,
      cache_bump hCacheNext,prefix_bump hPrefixNext⟩
    exact (hR.protected_indices _ (by unfold Protected;decide)).trans hJ
  obtain ⟨ticks,final,he,hPC,_,_,_,hInv,ht⟩:=countedLoop_execution_at loopProgram
    123010 123000 123091 0 1 (rowProgram.length+1) rows (18*cols+17)
      (by decide) (by decide) (guard_at _ _ _ _) Inv hBody rows 0 s (by omega)
        hpc hc.counter hc.rows_eq hc.one ⟨hc,hp⟩
  refine ⟨ticks,final,he,code_halted _ _ _ _ final hPC,?_,?_,?_⟩
  · simpa only [Nat.mul_comm,Nat.add_assoc] using ht
  · exact {hInv.1 with}
  · exact {hInv.2 with}

end NLARootStoredRowDivision
end
