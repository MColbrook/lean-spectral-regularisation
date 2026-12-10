module

public import SpectralRegularisation.Implementation.ReferenceCauchyPencilDeterminantSweepBodyWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAReferenceCauchyPencilDeterminantSweep
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree

def sweepReady (s : MachineState) : MachineState :=
  callResult 0 1 (run setupAssignments {s with pc:=0})

theorem sweepReady_execute (s : MachineState) (hp : s.pc=0) :
    execute sweepProgram 7 s=some (sweepReady s) := by
  have h:=program_correct setupAssignments {s with pc:=0} rfl
  exact execute_call 0 1 (program setupAssignments) (by decide) rfl s _ hp 6 h.1 h.2.1

theorem sweepReady_data (N k table p0 output arena : ℕ) (s : MachineState)
    (hN : s.indices 43400=N) (hK : s.indices 43401=k)
    (hT : s.indices 43402=table) (hP : s.indices 43403=p0)
    (hO : s.indices 43404=output) (hB : s.indices 43405=arena) :
    SweepData N k table p0 output arena 0 s (sweepReady s) := by
  constructor
  all_goals try simp [sweepReady,callResult,relocateState,NLAToomDFSController.jumpState,
    setupAssignments,run,applyAssignment,destination,value,hN,hK,hT,hP,hO,hB,Nat.mul_assoc,Nat.mul_comm]
  · intro i hi
    simp [sweepReady,callResult,relocateState,NLAToomDFSController.jumpState,
      setupAssignments,run,applyAssignment,destination,value,
      show i≠43407 by omega,show i≠43408 by omega,show i≠43409 by omega,
      show i≠43406 by omega,show i≠43410 by omega]

theorem sweep_loop (N k table p0 output arena done : ℕ) (original s : MachineState)
    (hTable : table+2*(N*k*k)≤output) (hP0 : p0+2*N≤output) (hBefore : output+2*N≤arena)
    (hp : s.pc=address 1) (hDone : done≤N)
    (h : SweepData N k table p0 output arena done original s) :
    ∃ ticks final,execute sweepProgram ticks s=some final ∧ final.pc=address 5 ∧
      ticks≤(N-done)*(NLAExactPivotDeterminantDraft.clock k+31)+1 ∧
      SweepData N k table p0 output arena N original final := by
  have go : ∀ remaining done,N=done+remaining → ∀ state : MachineState,state.pc=address 1 →
      SweepData N k table p0 output arena done original state →
      ∃ ticks final,execute sweepProgram ticks state=some final ∧ final.pc=address 5 ∧
        ticks≤remaining*(NLAExactPivotDeterminantDraft.clock k+31)+1 ∧
        SweepData N k table p0 output arena N original final := by
    intro remaining
    induction remaining with
    | zero =>
      intro done hN state hpc hs
      have hEq : done=N:=by omega
      refine ⟨1,{state with pc:=address 5},?_,rfl,by omega,?_⟩
      · simp [execute,step,guard_fetch state hpc,hs.counter,hs.count,hEq]
      · simpa only [hEq] using hs.pc_transfer (address 5)
    | succ remaining ih =>
      intro done hN state hpc hs
      obtain ⟨tb,next,hBody,hNextPc,hBodyClock,hn⟩:=one_iteration N k table p0 output arena done
        original state hpc (by omega) hTable hP0 hBefore hs
      obtain ⟨tt,final,hTail,hFinalPc,hTailClock,hFinal⟩:=ih (done+1) (by omega) next hNextPc hn
      refine ⟨tb+tt,final,?_,hFinalPc,?_,hFinal⟩
      · rw [execute_add,hBody,Option.bind_some];exact hTail
      · nlinarith only [hBodyClock,hTailClock]
  exact go (N-done) done (by omega) s hp h

theorem sweepProgram_correct (N k table p0 output arena : ℕ) (s : MachineState)
    (hp : s.pc=0) (hN : s.indices 43400=N) (hK : s.indices 43401=k)
    (hT : s.indices 43402=table) (hP : s.indices 43403=p0)
    (hO : s.indices 43404=output) (hB : s.indices 43405=arena)
    (hTable : table+2*(N*k*k)≤output) (hP0 : p0+2*N≤output) (hBefore : output+2*N≤arena) :
    ∃ ticks final,execute sweepProgram ticks s=some final ∧ Halted sweepProgram final ∧
      ticks≤N*(NLAExactPivotDeterminantDraft.clock k+31)+8 ∧
      (∀ j,j<N → readComplex final.memory output j=nodeValue k table p0 j s.memory) ∧
      (∀ x,(x<output ∨ output+2*N≤x) → (x<arena ∨ arena+2*k*k≤x) → final.memory x=s.memory x) ∧
      (∀ i,43500 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨tail,final,hTail,hPc,hClock,hData⟩:=sweep_loop N k table p0 output arena 0 s (sweepReady s)
    hTable hP0 hBefore rfl (by omega) (sweepReady_data N k table p0 output arena s hN hK hT hP hO hB)
  refine ⟨7+tail,final,?_,sweep_halted final hPc,by simp only [Nat.sub_zero] at hClock;omega,
    hData.completed,hData.memory,hData.indices,hData.reals⟩
  rw [execute_add,sweepReady_execute s hp,Option.bind_some];exact hTail

theorem sweepProgram_in_caller (before after : Program) (stop : Instruction)
    (N k table p0 output arena : ℕ) (s : MachineState)
    (hp : s.pc=before.length) (hN : s.indices 43400=N) (hK : s.indices 43401=k)
    (hT : s.indices 43402=table) (hP : s.indices 43403=p0)
    (hO : s.indices 43404=output) (hB : s.indices 43405=arena)
    (hTable : table+2*(N*k*k)≤output) (hP0 : p0+2*N≤output) (hBefore : output+2*N≤arena) :
    ∃ ticks final,execute (embedProgram before sweepProgram after stop) ticks s=some final ∧
      (embedProgram before sweepProgram after stop)[final.pc]?=some stop ∧
      ticks≤N*(NLAExactPivotDeterminantDraft.clock k+31)+8 ∧
      (∀ j,j<N → readComplex final.memory output j=nodeValue k table p0 j s.memory) ∧
      (∀ x,(x<output ∨ output+2*N≤x) → (x<arena ∨ arena+2*k*k≤x) → final.memory x=s.memory x) ∧
      (∀ i,43500 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → final.registers i=s.registers i) := by
  let start : MachineState:={s with pc:=0}
  obtain ⟨ticks,raw,hRun,hHalt,hClock,hValue,hMemory,hIndex,hReal⟩:=
    sweepProgram_correct N k table p0 output arena start rfl hN hK hT hP hO hB hTable hP0 hBefore
  have hStart : relocateState before.length start=s := by
    simp only [relocateState,start,Nat.add_zero,Nat.zero_add]
    rw [←hp]
  have hEmbed:=embedProgram_execute before sweepProgram after stop ticks start raw hRun
  rw [hStart] at hEmbed
  exact ⟨ticks,relocateState before.length raw,hEmbed,embedProgram_halt_target before sweepProgram after stop raw hHalt,
    hClock,hValue,hMemory,hIndex,hReal⟩

end NLAReferenceCauchyPencilDeterminantSweep
