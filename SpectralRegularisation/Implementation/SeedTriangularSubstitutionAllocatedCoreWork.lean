module

public import SpectralRegularisation.Implementation.SeedTriangularSubstitutionAllocatedStateWork

@[expose] public section

/-! The allocated producer executes save, actual ABI allocation and the full
ordinary substitution. Its conclusions refer to the original T/nu words. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedTriangularSubstitutionAllocatedCore
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAComplexSelectionMemory
  NLASeedTriangularSubstitutionAllocatedProgram NLASeedTriangularSubstitutionAllocatedSave
  NLASeedTriangularSubstitutionAllocatedState
open scoped BigOperators

def saved (initial : MachineState) : MachineState :=
  callResult 0 1 (run saveAssignments {initial with pc:=0})

def ready (initial : MachineState) : MachineState :=
  callResult 1 2 (run abiAssignments {saved initial with pc:=0})

structure CoreResult (initial current : MachineState) : Prop where
  cache : Cache initial current
  lower : ∀ i j : Fin (initial.indices 0),j < i →
    word current.memory (initial.indices 31) (i.val*initial.indices 0+j.val)=0
  diagonal : ∀ i : Fin (initial.indices 0),
    word current.memory (initial.indices 31) (i.val*initial.indices 0+i.val)=1
  recurrence : ∀ i j : Fin (initial.indices 0),i < j →
    (word initial.memory (initial.indices 91081) j.val-
      word initial.memory (initial.indices 91080) (i.val*initial.indices 0+i.val))*
        word current.memory (initial.indices 31) (i.val*initial.indices 0+j.val)=
      ∑ k : Fin (initial.indices 0),if i < k then
        word initial.memory (initial.indices 91080) (i.val*initial.indices 0+k.val)*
          word current.memory (initial.indices 31) (k.val*initial.indices 0+j.val) else 0
  memory : ∀ x,x < initial.indices 31 ∨ initial.indices 31+2*(initial.indices 0*initial.indices 0)+4 ≤ x →
    current.memory x=initial.memory x
  indices : ∀ i,90000 ≤ i → i < 100000 ∨ 102000 ≤ i → current.indices i=initial.indices i
  reals : ∀ i,26 ≤ i → current.registers i=initial.registers i

theorem core_execution (initial : MachineState) (hp : initial.pc=0)
    (hT : initial.indices 91080+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hV : initial.indices 91081+2*initial.indices 0 ≤ initial.indices 31)
    (hDiv : ∀ i j : Fin (initial.indices 0),i < j →
      word initial.memory (initial.indices 91081) j.val-
        word initial.memory (initial.indices 91080) (i.val*initial.indices 0+i.val)≠0) :
    ∃ ticks current,execute allocatedProgram ticks initial=some current ∧ current.pc=address 3 ∧
      ticks ≤ 200*(initial.indices 0+1)^3+44 ∧ CoreResult initial current := by
  have hsRaw:=program_correct saveAssignments {initial with pc:=0} rfl
  have heSave : execute allocatedProgram 37 initial=some (saved initial) :=
    execute_call 0 1 (program saveAssignments) (by decide) rfl initial
      (run saveAssignments {initial with pc:=0}) (by simpa only [address,blockLengths,List.take_zero,List.sum_nil] using hp)
      36 hsRaw.1 hsRaw.2.1
  have hcSave : Cache initial (saved initial) := by
    have hc:=(cache_saved {initial with pc:=0}).pc_transfer initial.pc (address 1)
    exact hc
  have haRaw:=program_correct abiAssignments {saved initial with pc:=0} rfl
  have heABI : execute allocatedProgram 6 (saved initial)=some (ready initial) :=
    execute_call 1 2 (program abiAssignments) (by decide) rfl (saved initial)
      (run abiAssignments {saved initial with pc:=0}) rfl 5 haRaw.1 haRaw.2.1
  have hcReady : Cache initial (ready initial) := by
    have hc:=(cache_abi hcSave).pc_transfer initial.pc (address 2)
    simpa only [ready,callResult,relocateState,NLASeedEigenvectorDirectState.run_pc_override] using hc
  have hABI :
      (ready initial).indices 101000=initial.indices 0 ∧
      (ready initial).indices 101001=initial.indices 91080 ∧
      (ready initial).indices 101002=initial.indices 91081 ∧
      (ready initial).indices 101003=initial.indices 31 ∧
      (ready initial).indices 101004=initial.indices 31+2*(initial.indices 0*initial.indices 0) := by
    simpa only [ready,callResult,relocateState,NLASeedEigenvectorDirectState.run_pc_override] using abi_values hcSave
  obtain ⟨hn,hmat,hval,hbasis,hscratch⟩:=hABI
  have hmReady : (ready initial).memory=initial.memory := by
    change (run abiAssignments {saved initial with pc:=0}).memory=initial.memory
    rw [run_memory]
    exact run_memory saveAssignments {initial with pc:=0}
  have hTRaw : (ready initial).indices 101001+2*((ready initial).indices 101000*(ready initial).indices 101000) ≤ (ready initial).indices 101003 := by
    rw [hmat,hn,hbasis];exact hT
  have hVRaw : (ready initial).indices 101002+2*(ready initial).indices 101000 ≤ (ready initial).indices 101003 := by
    rw [hval,hn,hbasis];exact hV
  have hSRaw : (ready initial).indices 101003+2*((ready initial).indices 101000*(ready initial).indices 101000) ≤ (ready initial).indices 101004 := by
    rw [hbasis,hn,hscratch]
  have hDivRaw : ∀ i j : Fin ((ready initial).indices 101000),i < j →
      word (ready initial).memory ((ready initial).indices 101002) j.val-
        word (ready initial).memory ((ready initial).indices 101001) (i.val*(ready initial).indices 101000+i.val)≠0 := by
    rw [hn]
    intro i j hij
    rw [hmReady,hval,hmat]
    exact hDiv i j hij
  obtain ⟨ticks,raw,heRaw,hhRaw,hpcRaw,hClock,hRaw⟩:=
    NLASeedTriangularSubstitution.substitutionProgram_correct {ready initial with pc:=0} rfl hTRaw hVRaw hSRaw hDivRaw
  let current:=callResult 2 3 raw
  have heSub : execute allocatedProgram (ticks+1) (ready initial)=some current :=
    execute_call 2 3 NLASeedTriangularSubstitutionProgram.substitutionProgram (by decide) rfl
      (ready initial) raw rfl ticks heRaw hhRaw
  have hr : NLASeedTriangularSubstitution.Result (ready initial) current :=
    ⟨hRaw.lower,hRaw.diagonal,hRaw.recurrence,hRaw.memory,hRaw.indices,hRaw.reals⟩
  have shape (m : ℕ) (hdim : (ready initial).indices 101000=m) :
      (∀ i j : Fin m,j < i → word current.memory ((ready initial).indices 101003) (i.val*m+j.val)=0) ∧
      (∀ i : Fin m,word current.memory ((ready initial).indices 101003) (i.val*m+i.val)=1) ∧
      (∀ i j : Fin m,i < j →
        (word (ready initial).memory ((ready initial).indices 101002) j.val-
          word (ready initial).memory ((ready initial).indices 101001) (i.val*m+i.val))*
          word current.memory ((ready initial).indices 101003) (i.val*m+j.val)=
        ∑ k : Fin m,if i < k then word (ready initial).memory ((ready initial).indices 101001) (i.val*m+k.val)*
          word current.memory ((ready initial).indices 101003) (k.val*m+j.val) else 0) := by
    cases hdim
    exact ⟨hr.lower,hr.diagonal,hr.recurrence⟩
  obtain ⟨hLower,hDiag,hRec⟩:=shape (initial.indices 0) hn
  have hCore : CoreResult initial current := by
    refine ⟨cache_substitution hcReady hr,?_,?_,?_,?_,?_,?_⟩
    · simpa only [hbasis] using hLower
    · simpa only [hbasis] using hDiag
    · simpa only [hbasis,hval,hmat,hmReady] using hRec
    · intro x hx
      have hm:=hr.memory x
        (by rw [hbasis,hn];omega)
        (by rw [hscratch];omega)
      exact hm.trans (congrFun hmReady x)
    · intro i hi hj
      have hSaved : (saved initial).indices i=initial.indices i :=
        save_index_frame {initial with pc:=0} i (by rcases hj with hj|hj <;> omega)
      have hReady : (ready initial).indices i=(saved initial).indices i :=
        abi_index_frame {saved initial with pc:=0} i (by rcases hj with hj|hj <;> omega)
      have hRawI:=hr.indices i (by omega) (by rcases hj with hj|hj <;> omega)
      exact hRawI.trans (hReady.trans hSaved)
    · intro i hi
      have hrReady : (ready initial).registers=initial.registers := by
        change (run abiAssignments {saved initial with pc:=0}).registers=initial.registers
        rw [run_reals]
        exact run_reals saveAssignments {initial with pc:=0}
      exact (hr.reals i hi).trans (congrFun hrReady i)
  have he1:=NLAScalarTrialSelector.execute_trans allocatedProgram 37 6 initial (saved initial) (ready initial) heSave heABI
  have heAll:=NLAScalarTrialSelector.execute_trans allocatedProgram _ (ticks+1) initial (ready initial) current he1 heSub
  refine ⟨37+6+(ticks+1),current,heAll,rfl,?_,hCore⟩
  have hc : ticks ≤ 200*(initial.indices 0+1)^3 := by simpa only [hn] using hClock
  omega

end NLASeedTriangularSubstitutionAllocatedCore
end
