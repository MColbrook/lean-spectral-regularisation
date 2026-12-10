module

/- Ordinary inputs and read-only loop invariant for the fixed large-gap scan.
   Original memory supplies every compared endpoint; no desired gap is input. -/
public import SpectralRegularisation.Implementation.AnnulusGapScanMachineWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAAnnulusGapScanData
open DeterministicSpectralRegularisation NLAAnnulusGapScanMachine

structure Inputs (g h left right : ℕ) (psi : ℝ) (s : MachineState) : Prop where
  lower : s.indices 1=g
  upper : s.indices 2=h
  leftBase : s.indices 15=left
  rightBase : s.indices 16=right
  factor : s.registers 5=psi

structure Cache (g h left right : ℕ) (psi : ℝ) (k : ℕ) (s : MachineState) : Prop
    extends Inputs g h left right psi s where
  cursor : s.indices 4=k
  limit : s.indices 8=h+1
  one : s.indices 6=1
  flag : s.indices 3=0

structure Invariant (g h left right : ℕ) (psi : ℝ) (original : MachineState)
    (k : ℕ) (s : MachineState) : Prop extends Cache g h left right psi k s where
  memory : s.memory=original.memory
  previous : ∀ t,g≤t → t<k → original.memory (left+t)<original.memory (right+(t-1))*psi
  indexFrame : ∀ i,i≤2 ∨ 20 ≤ i → s.indices i=original.indices i
  realFrame : ∀ i,3 ≤ i → s.registers i=original.registers i

structure Completed (g h left right : ℕ) (psi : ℝ) (original s : MachineState) : Prop
    extends Inputs g h left right psi s where
  cursorLower : g≤s.indices 4
  cursorUpper : s.indices 4≤h+1
  result : (s.indices 3=0 ∧ s.indices 4=h+1) ∨
    (s.indices 3=1 ∧ s.indices 4≤h ∧
      original.memory (right+(s.indices 4-1))*psi≤original.memory (left+s.indices 4) ∧
      s.registers 0=original.memory (right+(s.indices 4-1)) ∧
      s.registers 1=original.memory (left+s.indices 4))
  previous : ∀ t,g≤t → t<s.indices 4 → original.memory (left+t)<original.memory (right+(t-1))*psi
  memory : s.memory=original.memory
  indexFrame : ∀ i,i≤2 ∨ 20 ≤ i → s.indices i=original.indices i
  realFrame : ∀ i,3 ≤ i → s.registers i=original.registers i

theorem initial_invariant (g h left right : ℕ) (psi : ℝ) (s : MachineState)
    (hInput : Inputs g h left right psi s) :
    Invariant g h left right psi s g (setupState s) := by
  have hInp : Inputs g h left right psi (setupState s) := by
    exact ⟨by simpa [setupState] using hInput.lower,
      by simpa [setupState] using hInput.upper,
      by simpa [setupState] using hInput.leftBase,
      by simpa [setupState] using hInput.rightBase,hInput.factor⟩
  have hCache : Cache g h left right psi g (setupState s) := by
    refine ⟨hInp,?_,?_,?_,?_⟩
    · simpa [setupState] using hInput.lower
    · simpa [setupState] using hInput.upper
    · simp [setupState]
    · simp [setupState]
  refine ⟨hCache,rfl,?_,?_,?_⟩
  · intro t hLo hHi
    omega
  · intro i hi
    exact (states_indices s i (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)).1
  · intro i hi
    rfl

theorem skip_invariant (g h left right k : ℕ) (psi : ℝ) (original s : MachineState)
    (hInv : Invariant g h left right psi original k s)
    (hFail : original.memory (left+k)<original.memory (right+(k-1))*psi) :
    Invariant g h left right psi original (k+1) (skipState s) := by
  have hInp : Inputs g h left right psi (skipState s) := by
    exact ⟨by simpa [skipState,loadedState] using hInv.lower,
      by simpa [skipState,loadedState] using hInv.upper,
      by simpa [skipState,loadedState] using hInv.leftBase,
      by simpa [skipState,loadedState] using hInv.rightBase,
      by simpa [skipState,loadedState] using hInv.factor⟩
  have hCache : Cache g h left right psi (k+1) (skipState s) := by
    refine ⟨hInp,?_,?_,?_,?_⟩
    · simp [skipState,hInv.cursor]
    · simpa [skipState,loadedState] using hInv.limit
    · simpa [skipState,loadedState] using hInv.one
    · simpa [skipState,loadedState] using hInv.flag
  refine ⟨hCache,hInv.memory,?_,?_,?_⟩
  · intro t hLo hHi
    by_cases hOld : t<k
    · exact hInv.previous t hLo hOld
    · have hEq : t=k := by omega
      simpa only [hEq] using hFail
  · intro i hi
    exact ((states_indices s i (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)).2.2.1).trans (hInv.indexFrame i hi)
  · intro i hi
    exact ((states_registers s i hi).2.2.1).trans (hInv.realFrame i hi)

theorem found_completed (g h left right k : ℕ) (psi : ℝ) (original s : MachineState)
    (hInv : Invariant g h left right psi original k s) (hgk : g≤k) (hkh : k≤h)
    (hGap : original.memory (right+(k-1))*psi≤original.memory (left+k)) :
    Completed g h left right psi original (foundState s) := by
  have hInp : Inputs g h left right psi (foundState s) := by
    exact ⟨by simpa [foundState,loadedState] using hInv.lower,
      by simpa [foundState,loadedState] using hInv.upper,
      by simpa [foundState,loadedState] using hInv.leftBase,
      by simpa [foundState,loadedState] using hInv.rightBase,
      by simpa [foundState,loadedState] using hInv.factor⟩
  have hK : (foundState s).indices 4=k := by simpa [foundState,loadedState] using hInv.cursor
  refine ⟨hInp,by simpa only [hK] using hgk,by rw [hK];omega,?_,?_,hInv.memory,?_,?_⟩
  · right
    refine ⟨by simp [foundState],by simpa only [hK] using hkh,?_,?_,?_⟩
    · simpa only [hK] using hGap
    · simp [foundState,loadedState,hInv.rightBase,hInv.cursor,hInv.memory]
    · simp [foundState,loadedState,hInv.leftBase,hInv.cursor,hInv.memory]
  · simpa only [hK] using hInv.previous
  · intro i hi
    exact ((states_indices s i (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)).2.2.2.1).trans (hInv.indexFrame i hi)
  · intro i hi
    exact ((states_registers s i hi).2.2.2.1).trans (hInv.realFrame i hi)

theorem exhausted_completed (g h left right k : ℕ) (psi : ℝ) (original s : MachineState)
    (hInv : Invariant g h left right psi original k s) (hgk : g≤k) (hEnd : k=h+1) :
    Completed g h left right psi original (exhaustedState s) := by
  refine ⟨⟨hInv.lower,hInv.upper,hInv.leftBase,hInv.rightBase,hInv.factor⟩,
    ?_,?_,Or.inl ⟨hInv.flag,?_⟩,?_,hInv.memory,hInv.indexFrame,hInv.realFrame⟩
  · simpa only [exhaustedState,hInv.cursor] using hgk
  · simp only [exhaustedState,hInv.cursor,hEnd,le_refl]
  · exact hInv.cursor.trans hEnd
  · simpa only [exhaustedState,hInv.cursor] using hInv.previous

end NLAAnnulusGapScanData
end
