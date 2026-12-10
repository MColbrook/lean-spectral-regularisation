module

public import SpectralRegularisation.Implementation.RootSeedInitializedArrayExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedInitializedMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootSeedStages

def preparedState (initial a : MachineState) : MachineState :=
  shiftedFinal preparationSources
    {etaState {reductionState initial {a with pc:=0} with pc:=0} with pc:=0}

def reductionEntryState (initial a : MachineState) : MachineState :=
  {preparedState initial a with pc:=0,memory:=a.memory,indices:=(reductionState initial a).indices}

theorem prepared_fields (s a : MachineState) :
    (preparedState s a).memory=a.memory ∧
    (preparedState s a).indices=(reductionState s a).indices ∧
    (preparedState s a).registers 88=a.registers 89/128 ∧
    (∀r, 89 ≤ r → (preparedState s a).registers r=a.registers r) :=by
  have h:=shiftedFinal_fields preparationSources
    {etaState {reductionState s {a with pc:=0} with pc:=0} with pc:=0}
  obtain ⟨hm,hi,he,hr⟩:=eta_fields {reductionState s {a with pc:=0} with pc:=0}
  refine ⟨h.1,?_,(congrFun h.2.1 88).trans he,?_⟩
  · exact h.2.2
  · intro r hr'
    exact (congrFun h.2.1 r).trans (hr r hr')

theorem prepared_cache {s a : MachineState} (h : ArrayData s a) :
    Cache s (preparedState s a) :=by
  apply (reduction_cache h.cache).preserved
  intro i _
  exact congrFun (prepared_fields s a).2.1 i

theorem prepared_layout (s a : MachineState) (hL : Layout s) :
    NLARootSeedReductionMachine.Layout (preparedState s a) :=by
  have h:=reduction_layout s a hL
  have hi:=(prepared_fields s a).2.1
  constructor
  · simpa only [hi] using h.count
  · simpa only [hi] using h.hu
  · simpa only [hi] using h.uv
  · simpa only [hi] using h.vk
  · simpa only [hi] using h.kw
  · simpa only [hi] using h.wx
  · simpa only [hi] using h.xy

theorem prepared_high (s a : MachineState) (i : ℕ) (hi : 61100 ≤ i) :
    (preparedState s a).indices i=a.indices i :=by
  rw [(prepared_fields s a).2.1]
  simp [reductionState,Function.update_apply,show i ≠ 0 by omega,
    show i ≠ 15 by omega,show i ≠ 16 by omega,show i ≠ 17 by omega,
    show i ≠ 18 by omega,show i ≠ 19 by omega,show i ≠ 20 by omega,
    show i ≠ 21 by omega,show i ≠ 22 by omega]

theorem prepared_reset_eq (s a : MachineState) :
    {preparedState s a with pc:=0}=reductionEntryState s a :=by
  unfold reductionEntryState
  rw [←(prepared_fields s a).1,←(prepared_fields s a).2.1]

theorem entry_layout (s a : MachineState) (hL : Layout s) :
    NLARootSeedReductionMachine.Layout (reductionEntryState s a) :=by
  have h:=reduction_layout s a hL
  exact ⟨h.count,h.hu,h.uv,h.vk,h.kw,h.wx,h.xy⟩

theorem entry_cache {s a : MachineState} (hA : ArrayData s a) :
    Cache s (reductionEntryState s a) :=
  (reduction_cache hA.cache).preserved (fun _ _ => rfl)

theorem preparation_runs (s : MachineState) (hL : Layout s) (hpc : s.pc=0) :
    ∃t a, StageRuns preparationSources s t (preparedState s a) ∧
      t ≤ 30*s.indices 0*s.indices 0+4*s.indices 0+3*chosenBits (s.indices 0)+119 ∧
      ArrayData s a :=by
  obtain ⟨ta,a,heA,hhA,htA,hA⟩:=arrayProgram_correct s hL hpc
  obtain ⟨heR,hhR⟩:=reduction_setup_execute (hA.cache.pc_transfer 0) hA.saved_bits rfl
  obtain ⟨heE,hhE⟩:=eta_execute {reductionState s {a with pc:=0} with pc:=0} rfl
  have hNil : StageRuns [] {etaState {reductionState s {a with pc:=0} with pc:=0} with pc:=0}
      0 {etaState {reductionState s {a with pc:=0} with pc:=0} with pc:=0}:=⟨rfl,rfl,rfl⟩
  have h3:=prepend_runs heE hhE hNil
  have h2:=prepend_runs heR hhR h3
  have h1:=prepend_runs heA hhA h2
  refine ⟨ta+1+9+1+2+1,a,?_,by omega,hA⟩
  simpa only [preparationSources,preparedState,shiftedFinal,List.foldr_cons,
    List.foldr_nil,Nat.add_assoc,Nat.add_zero] using h1

theorem preparationProgram_correct (s : MachineState) (hL : Layout s) (hpc : s.pc=0) :
    ∃t a, execute preparationProgram t s=some (preparedState s a) ∧
      Halted preparationProgram (preparedState s a) ∧
      t ≤ 30*s.indices 0*s.indices 0+4*s.indices 0+3*chosenBits (s.indices 0)+119 ∧
      ArrayData s a :=by
  obtain ⟨t,a,hr,ht,ho⟩:=preparation_runs s hL hpc
  exact ⟨t,a,stages_execute hr,stages_halted hr,ht,ho⟩

end NLARootSeedInitializedMachine
end
