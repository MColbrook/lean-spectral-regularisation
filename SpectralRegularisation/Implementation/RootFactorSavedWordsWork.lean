module

public import SpectralRegularisation.Implementation.RootFactorFrameWordsWork
public import SpectralRegularisation.Implementation.RootFactorReturnProgramWork

@[expose] public section

/-! The actual two-pointer stores establish exactly the next decoder's
sixteen-word promise. No decoded state or initialized spare word is assumed. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFactorSavedWords
open DeterministicSpectralRegularisation NLARootFactorFrameWords NLARootFactorReturn

theorem store_normalized_sources
    (m b source arena top phase B k Fo Go tag base inner outer : ℕ) (s : MachineState)
    (hBase : s.indices 33510=base) (hInner : s.indices 33511=inner) (hOuter : s.indices 33512=outer)
    (hSaved : ∀ i<16,s.memory (base+i)=
      ((returnWords m b source arena top phase B k 0 0 0 0 Fo Go tag).getD i 0:ℝ)) :
    ∀ i<16,(storedPair 8 33511 33512 s).memory (base+i)=
      ((returnWords m b source arena top phase B k inner outer 0 0 Fo Go tag).getD i 0:ℝ) := by
  intro i hi
  by_cases h8 : i=8
  · subst i
    simpa [hBase,hInner,returnWords] using (storePair_words 8 33511 33512 s).1
  by_cases h9 : i=9
  · subst i
    simpa [hBase,hOuter,returnWords,Nat.add_assoc] using (storePair_words 8 33511 33512 s).2
  have hKeep:=storePair_preserves_other_frame_words 8 33511 33512 base s hBase i h8 (by omega)
  have hEq : (returnWords m b source arena top phase B k 0 0 0 0 Fo Go tag).getD i 0=
      (returnWords m b source arena top phase B k inner outer 0 0 Fo Go tag).getD i 0 := by
    interval_cases i <;> simp_all [returnWords]
  exact hKeep.trans ((hSaved i hi).trans (congrArg (fun n : ℕ => (n:ℝ)) hEq))

theorem store_first_child
    (m b source arena top phase B k inner outer Fo Go tag base roots front : ℕ) (s : MachineState)
    (hBase : s.indices 33510=base) (hRoots : s.indices 33201=roots) (hFront : s.indices 33202=front)
    (hSaved : ∀ i<16,s.memory (base+i)=
      ((returnWords m b source arena top phase B k inner outer 0 0 Fo Go tag).getD i 0:ℝ)) :
    ∀ i<16,(storedPair 10 33201 33202 s).memory (base+i)=
      ((returnWords m b source arena top phase B k inner outer roots front Fo Go tag).getD i 0:ℝ) := by
  intro i hi
  by_cases h10 : i=10
  · subst i
    simpa [hBase,hRoots,returnWords] using (storePair_words 10 33201 33202 s).1
  by_cases h11 : i=11
  · subst i
    simpa [hBase,hFront,returnWords,Nat.add_assoc] using (storePair_words 10 33201 33202 s).2
  have hKeep:=storePair_preserves_other_frame_words 10 33201 33202 base s hBase i h10 (by omega)
  have hEq : (returnWords m b source arena top phase B k inner outer 0 0 Fo Go tag).getD i 0=
      (returnWords m b source arena top phase B k inner outer roots front Fo Go tag).getD i 0 := by
    interval_cases i <;> simp_all [returnWords]
  exact hKeep.trans ((hSaved i hi).trans (congrArg (fun n : ℕ => (n:ℝ)) hEq))

end NLARootFactorSavedWords
end
