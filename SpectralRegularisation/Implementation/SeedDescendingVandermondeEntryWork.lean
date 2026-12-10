module

public import SpectralRegularisation.Implementation.SeedDescendingVandermondeStateWork
public import SpectralRegularisation.Implementation.SeedDescendingVandermondeMemoryWork
public import SpectralRegularisation.Implementation.SeedEigenvectorWorkspaceWork

@[expose] public section

/-! One fully executed Vandermonde entry, including the existing complex
binary-power call and both real-word stores. Its witnesses are constructed. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedDescendingVandermondeEntry
open DeterministicSpectralRegularisation NLASeedDescendingVandermondeProgram
  NLASeedDescendingVandermondeState NLASeedDescendingVandermondeMemory
  NLAComplexSelectionMemory NLAComplexIntegerPower

structure Invariant (n nodeBase output i j : ℕ) (initial s : MachineState) : Prop
    extends Parameters n nodeBase output s where
  pc : s.pc=address 3
  row : s.indices 98100=i
  column : s.indices 98101=j
  exponent : s.indices 1120=n-1-i
  words : ∀ t,t < i*n+j → word s.memory output t=expectedWord n nodeBase initial.memory t
  memory : ∀ x,x < output ∨ output+2*(n*n) ≤ x → s.memory x=initial.memory x

theorem Invariant.pc_reset {n nodes output i j : ℕ} {initial s : MachineState}
    (h : Invariant n nodes output i j initial s) :
    Invariant n nodes output i j initial {s with pc:=address 3} :=
  ⟨h.toParameters.pc_transfer _,rfl,h.row,h.column,h.exponent,h.words,h.memory⟩

theorem entry_correct (n nodes output i j : ℕ) (initial s : MachineState)
    (h : Invariant n nodes output i j initial s)
    (hi : i < n) (hj : j < n) (hspan : nodes+2*n ≤ output) :
    ∃ ticks final,execute vandermondeProgram ticks s=some final ∧
      Invariant n nodes output i (j+1) initial final ∧ ticks ≤ 22*n+29 := by
  let s4 : MachineState:={s with pc:=address 4}
  let loaded : MachineState:=callResult 4 5 (entryState s)
  have heGuard:=guard_execution 3 98101 98000 (address 4) (address 7)
    (by decide) rfl s h.pc
  simp only [h.column,h.count,if_pos hj] at heGuard
  have hentry:=entry_execution {s4 with pc:=0} rfl h.one h.two
  have heLoad : execute vandermondeProgram 11 s4=some loaded :=
    execute_call 4 5 entrySetup (by decide) rfl s4 (entryState s) rfl 10 hentry.1 hentry.2
  obtain ⟨hEI,hEP,hEQ,hER,hEJ,hEE,hEM⟩:=entry_values s
  have hLoadedParams : Parameters n nodes output loaded :=
    (entry_parameters h.toParameters).call_transfer 4 5
  have hLoadedExponent : loaded.indices 1120=n-1-i := by
    change (entryState s).indices 1120=n-1-i
    exact hEE.trans h.exponent
  have hLoadedValue : inputValue loaded=word initial.memory nodes j := by
    change inputValue (entryState s)=word initial.memory nodes j
    rw [hEI,h.nodes,h.column]
    exact source_word_preserved initial.memory s.memory n nodes output j hspan hj h.memory
  obtain ⟨pt,powered,hePowerRaw,hhPower,hpcPower,hclock,hvalue,hN1,hN0,hR0,hR1,hMem,hMeta,hRe,hIm,hReal⟩:=
    naturalPowerProgram_correct (n-1-i) {loaded with pc:=0} rfl hLoadedExponent
  let powerReturned : MachineState:=callResult 5 6 powered
  have hePower : execute vandermondeProgram (pt+1) loaded=some powerReturned :=
    execute_call 5 6 naturalPowerProgram (by decide) rfl loaded powered rfl pt hePowerRaw hhPower
  have hPF (k : ℕ) (hk : 5 ≤ k) : powerReturned.indices k=loaded.indices k :=
    hMeta k hk
  have hpParams : Parameters n nodes output powerReturned := by
    apply hLoadedParams.transfer
    intro k hk
    apply hPF k
    simp only [fixedIndices,List.mem_cons,List.not_mem_nil,or_false] at hk
    omega
  have hPRow : powerReturned.indices 98100=i := by
    rw [hPF _ (by omega)]
    exact hER.trans h.row
  have hPColumn : powerReturned.indices 98101=j := by
    rw [hPF _ (by omega)]
    exact hEJ.trans h.column
  have hPExponent : powerReturned.indices 1120=n-1-i := by
    rw [hPF _ (by omega)]
    exact hLoadedExponent
  have hPOut : powerReturned.indices 98104=output+2*(i*n+j) := by
    rw [hPF _ (by omega)]
    change (entryState s).indices 98104=_
    rw [hEP,h.outputWord,h.row,h.count,h.column]
  have hPImag : powerReturned.indices 98105=output+2*(i*n+j)+1 := by
    rw [hPF _ (by omega)]
    change (entryState s).indices 98105=_
    rw [hEQ,h.outputWord,h.row,h.count,h.column]
  have hPowerMem : powerReturned.memory=s.memory := hMem.trans hEM
  have hPowerValue : accumulatorValue powerReturned=(word initial.memory nodes j)^(n-1-i) := by
    change accumulatorValue powered=(word initial.memory nodes j)^(n-1-i)
    change accumulatorValue powered=(inputValue loaded)^(n-1-i) at hvalue
    rw [hLoadedValue] at hvalue
    exact hvalue
  let final : MachineState:=callResult 6 3 (storeState powerReturned)
  have hstore:=store_execution {powerReturned with pc:=0} rfl hpParams.one
  have heStore : execute vandermondeProgram 4 powerReturned=some final :=
    execute_call 6 3 store (by decide) rfl powerReturned (storeState powerReturned) rfl 3 hstore.1 hstore.2
  have hm : final.memory=putWord s.memory output (i*n+j)
      (expectedWord n nodes initial.memory (i*n+j)) := by
    change (storeState powerReturned).memory=_
    rw [store_memory powerReturned output (i*n+j) hPOut hPImag,hPowerMem,hPowerValue,
      expectedWord_flatten n nodes initial.memory i j hj]
  have he1:=NLAScalarTrialSelector.execute_trans vandermondeProgram 1 11 s s4 loaded heGuard heLoad
  have he2:=NLAScalarTrialSelector.execute_trans vandermondeProgram _ (pt+1) s loaded powerReturned he1 hePower
  have heAll:=NLAScalarTrialSelector.execute_trans vandermondeProgram _ 4 s powerReturned final he2 heStore
  refine ⟨1+11+(pt+1)+4,final,heAll,?_,?_⟩
  · refine ⟨(store_parameters hpParams).call_transfer 6 3,rfl,?_,?_,?_,?_,?_⟩
    · change (storeState powerReturned).indices 98100=i
      simpa [storeState] using hPRow
    · change (storeState powerReturned).indices 98101=j+1
      simp [storeState,hPColumn]
    · change (storeState powerReturned).indices 1120=n-1-i
      simpa [storeState] using hPExponent
    · intro t ht
      rw [hm]
      by_cases hold : t < i*n+j
      · rw [putWord_other _ _ _ _ _ (by omega)]
        exact h.words t hold
      · have heq : t=i*n+j := by omega
        subst t
        exact putWord_same _ _ _ _
    · intro x hx
      rw [hm]
      have hflat:=flatten_lt n i j hi hj
      exact (putWord_outside _ _ _ _ x (by omega) (by omega)).trans (h.memory x hx)
  · have hc:=NLASeedEigenvectorWorkspace.power_clock_le n i hi
    omega

end NLASeedDescendingVandermondeEntry
end
