module

public import SpectralRegularisation.Implementation.SeedTriangularInverseStateWork

@[expose] public section

/-! The actual fixed backend is run on the stored S words. The existing
workspace bound closes the newly computed allocation and full memory frame. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedTriangularInverseCore
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAMatrixMemoryRefinement
  NLASeedTriangularInverseProgram NLASeedTriangularInverseSave NLASeedTriangularInverseState

def saved (q R : ℕ) (kernel : Program) (initial : MachineState) : MachineState :=
  callResult kernel 0 1 (run (saveAssignments q R) {initial with pc:=0})

def ready (q R : ℕ) (kernel : Program) (initial : MachineState) : MachineState :=
  callResult kernel 1 2 (run abiAssignments {saved q R kernel initial with pc:=0})

structure CoreResult (q R : ℕ) (initial current : MachineState) : Prop where
  cache : Cache q R initial current
  left_inverse : readMatrix current.memory (initial.indices 31) (initial.indices 0)*
    readMatrix initial.memory (initial.indices 91082) (initial.indices 0)=1
  right_inverse : readMatrix initial.memory (initial.indices 91082) (initial.indices 0)*
    readMatrix current.memory (initial.indices 31) (initial.indices 0)=1
  memory : ∀ x,x < initial.indices 31 ∨
    initial.indices 31+2*(initial.indices 0*initial.indices 0)+
      NLARootSeedInverseWorkspace.workspaceCoefficient q R*(initial.indices 0+1)^2 ≤ x →
    current.memory x=initial.memory x
  indices : ∀ i,1303 ≤ i → i < 100000 ∨ 101000 ≤ i → current.indices i=initial.indices i
  reals : ∀ i,9 ≤ i → current.registers i=initial.registers i

theorem backend_execution (q R : ℕ) (kernel : Program) (C : ℝ)
    (hq : 2 ≤ q) (hBackend : NLAExternalUniformInverseBackend.StandaloneSpec kernel q R 3 C)
    (initial : MachineState) (hp : initial.pc=0) (hn : 2 ≤ initial.indices 0)
    (hSpan : initial.indices 91082+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hUnit : IsUnit (readMatrix initial.memory (initial.indices 91082) (initial.indices 0))) :
    ∃ ticks inverseTicks current,execute (inverseProgram q R kernel) ticks initial=some current ∧
      current.pc=address kernel 3 ∧ ticks=inverseTicks+44 ∧
      (inverseTicks:ℝ) ≤ C*((max 1 (initial.indices 0):ℕ):ℝ)^(3:ℝ) ∧ CoreResult q R initial current := by
  have hsRaw:=program_correct (saveAssignments q R) {initial with pc:=0} rfl
  have heSave : execute (inverseProgram q R kernel) 39 initial=some (saved q R kernel initial) :=
    execute_call q R kernel 0 1 (program (saveAssignments q R)) (by decide) rfl initial
      (run (saveAssignments q R) {initial with pc:=0})
      (by simpa only [address,blockLengths,List.take_zero,List.sum_nil] using hp)
      38 hsRaw.1 hsRaw.2.1
  have hcSave : Cache q R initial (saved q R kernel initial) :=
    (cache_saved q R {initial with pc:=0}).pc_transfer initial.pc (address kernel 1)
  have haRaw:=program_correct abiAssignments {saved q R kernel initial with pc:=0} rfl
  have heABI : execute (inverseProgram q R kernel) 4 (saved q R kernel initial)=some (ready q R kernel initial) :=
    execute_call q R kernel 1 2 (program abiAssignments) (by decide) rfl (saved q R kernel initial)
      (run abiAssignments {saved q R kernel initial with pc:=0}) rfl 3 haRaw.1 haRaw.2.1
  have hcReady : Cache q R initial (ready q R kernel initial) := by
    have hc:=(cache_abi hcSave).pc_transfer initial.pc (address kernel 2)
    simpa only [ready,callResult,relocateState,NLASeedEigenvectorDirectState.run_pc_override] using hc
  have hABI :
      (ready q R kernel initial).indices 1300=initial.indices 0 ∧
      (ready q R kernel initial).indices 1301=initial.indices 91082 ∧
      (ready q R kernel initial).indices 1302=initial.indices 31 := by
    simpa only [ready,callResult,relocateState,NLASeedEigenvectorDirectState.run_pc_override] using abi_values hcSave
  have hmReady : (ready q R kernel initial).memory=initial.memory := by
    change (run abiAssignments {saved q R kernel initial with pc:=0}).memory=initial.memory
    rw [run_memory]
    exact run_memory (saveAssignments q R) {initial with pc:=0}
  have hUnitReady : IsUnit (readMatrix (ready q R kernel initial).memory (initial.indices 91082) (initial.indices 0)) := by
    rw [hmReady]
    exact hUnit
  obtain ⟨inverseTicks,raw,heRaw,hhRaw,hpcRaw,hClock,hLeft,hRight,hMemory,hIndices,hReals⟩:=
    hBackend (initial.indices 0) (initial.indices 91082) (initial.indices 31)
      {ready q R kernel initial with pc:=0} rfl hABI.1 hABI.2.1 hABI.2.2 hUnitReady
  let current:=callResult kernel 2 3 raw
  have heInverse : execute (inverseProgram q R kernel) (inverseTicks+1) (ready q R kernel initial)=some current :=
    execute_call q R kernel 2 3 kernel (by decide) rfl (ready q R kernel initial) raw rfl
      inverseTicks heRaw hhRaw
  have hFresh : NLAUniformGramInverseRootSetup.freshBase (initial.indices 0)
      (initial.indices 91082) (initial.indices 31)=initial.indices 31+2*(initial.indices 0*initial.indices 0) := by
    unfold NLAUniformGramInverseRootSetup.freshBase
    simp only [Nat.mul_assoc]
    exact max_eq_right (by omega)
  have hEnd : NLAUniformGramInverseRoot.workspaceEnd q R (initial.indices 0)
      (initial.indices 91082) (initial.indices 31) ≤ initial.indices 31+2*(initial.indices 0*initial.indices 0)+
        NLARootSeedInverseWorkspace.workspaceCoefficient q R*(initial.indices 0+1)^2 := by
    have he:=NLARootSeedInverseWorkspace.inverse_workspace_bound q R (initial.indices 0)
      (initial.indices 91082) (initial.indices 31) hq hn
    simpa only [NLARootSeedInverseWorkspace.workspaceCap,hFresh] using he
  have hCore : CoreResult q R initial current := by
    refine ⟨hcReady.transfer (fun i hi=>hIndices i (by have := hi.1;omega)),?_,?_,?_,?_,?_⟩
    · simpa only [current,callResult,relocateState,hmReady] using hLeft
    · simpa only [current,callResult,relocateState,hmReady] using hRight
    · intro x hx
      have hm:=hMemory x
        (by simp only [Nat.mul_assoc];rcases hx with hx|hx <;> omega)
        (by rw [hFresh];rcases hx with hx|hx <;> omega)
      exact hm.trans (congrFun hmReady x)
    · intro i hi hj
      have hs : (saved q R kernel initial).indices i=initial.indices i :=
        save_index_frame q R {initial with pc:=0} i hj
      have ha : (ready q R kernel initial).indices i=(saved q R kernel initial).indices i :=
        abi_index_frame {saved q R kernel initial with pc:=0} i hi
      exact (hIndices i (by omega)).trans (ha.trans hs)
    · intro i hi
      have hrReady : (ready q R kernel initial).registers=initial.registers := by
        change (run abiAssignments {saved q R kernel initial with pc:=0}).registers=initial.registers
        rw [run_reals]
        exact run_reals (saveAssignments q R) {initial with pc:=0}
      exact (hReals i hi).trans (congrFun hrReady i)
  have he1:=NLAScalarTrialSelector.execute_trans (inverseProgram q R kernel) 39 4 initial
    (saved q R kernel initial) (ready q R kernel initial) heSave heABI
  have heAll:=NLAScalarTrialSelector.execute_trans (inverseProgram q R kernel) _ (inverseTicks+1)
    initial (ready q R kernel initial) current he1 heInverse
  exact ⟨39+4+(inverseTicks+1),inverseTicks,current,heAll,rfl,by omega,hClock,hCore⟩

end NLASeedTriangularInverseCore
end
