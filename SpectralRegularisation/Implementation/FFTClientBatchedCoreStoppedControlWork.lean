module

/- Attributed source port of BatchedCoreStoppedControlWork; original pinned source SHA256 e57992a4ec7c7f4e630b6a6814a8f31c2d91efc382fe49d1c74233a660147870. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedDataWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreStoppedControl
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedCoreStoppedProgram NLAFFTClientBatchedCoreStoppedCode NLAFFTClientBatchedCoreStoppedData
variable {q R : ℕ}

theorem guard_fetch_first (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) :
    (stoppedProgram K scheme)[address K scheme 1]?=
      some (.indexAdd 26026 26021 26021 (address K scheme 1+1)) := by
  rw [program_split K scheme 1 (by decide),←beforeBlocks_length K scheme 1 (by decide)]
  simp [block,NLAFFTClientBatchedCoreStoppedProgram.guard,beforeBlocks_length K scheme 1 (by decide)]

theorem guard_fetch_second (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) :
    (stoppedProgram K scheme)[address K scheme 1+1]?=
      some (.indexBranchLT 26026 26001 (address K scheme 2) (address K scheme 9)) := by
  rw [program_split K scheme 1 (by decide),←beforeBlocks_length K scheme 1 (by decide)]
  simp [block,NLAFFTClientBatchedCoreStoppedProgram.guard]

def guardedState (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (s : MachineState) : MachineState :=
  {s with
    pc:=(if 2*s.indices 26021<s.indices 26001 then address K scheme 2 else address K scheme 9)
    indices:=Function.update s.indices 26026 (s.indices 26021+s.indices 26021)}

theorem guard_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (s : MachineState) (hpc : s.pc=address K scheme 1) :
    execute (stoppedProgram K scheme) 2 s=some (guardedState K scheme s) := by
  by_cases h : 2*s.indices 26021<s.indices 26001
  · simp [execute,step,hpc,guard_fetch_first,guard_fetch_second,guardedState,
      show s.indices 26021+s.indices 26021=2*s.indices 26021 by omega,h]
  · simp [execute,step,hpc,guard_fetch_first,guard_fetch_second,guardedState,
      show s.indices 26021+s.indices 26021=2*s.indices 26021 by omega,h]

theorem assignments_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (b next : ℕ) (a : List Assignment) (hb : b<12)
    (hBlock : block K scheme b=call K scheme b next (program a))
    (s : MachineState) (hpc : s.pc=address K scheme b) :
    execute (stoppedProgram K scheme) (a.length+1) s=
      some (callResult K scheme b next (run a {s with pc:=0})) := by
  obtain ⟨he,hh,_⟩:=program_correct a {s with pc:=0} rfl
  exact execute_call K scheme b next (program a) hb hBlock s _ hpc a.length he hh

theorem half_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (h : ℕ) (s : MachineState) (hpc : s.pc=address K scheme 2)
    (hN : s.indices 26022=2*h) (hZero : s.indices 26030=0) :
    ∃ t,execute (stoppedProgram K scheme) (3*h+8) s=some t ∧
      t.pc=address K scheme 4 ∧ t.indices 1611=h ∧
      t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i,1613 ≤ i → t.indices i=s.indices i) := by
  let a:=callResult K scheme 2 3 (run halfAssignments {s with pc:=0})
  have ea : execute (stoppedProgram K scheme) 3 s=some a :=
    assignments_execute K scheme 2 3 halfAssignments (by decide) rfl s hpc
  have haN : a.indices 1600=2*h := by
    simp [a,callResult,relocateState,halfAssignments,run,applyAssignment,destination,value,hN,hZero]
  have haW : a.indices 1601=2 := by
    simp [a,callResult,relocateState,halfAssignments,run,applyAssignment,destination,value]
  obtain ⟨b,eb,hb,pb,_,hCount,_,_,_,mb,rb,ib⟩:=
    NLANaturalTileCover.coverProgram_correct (2*h) 2 (by decide) {a with pc:=0} rfl haN haW
  have eb':=execute_call K scheme 3 4 NLANaturalTileCover.coverProgram
    (by decide) rfl a b rfl _ eb hb
  let t:=callResult K scheme 3 4 b
  refine ⟨t,?_,rfl,?_,?_,?_,?_⟩
  · rw [show 3*h+8=3+((3*NLAThinProductBlocking.blockCount (2*h) 2+4)+1) by rw [half_count];omega,
      execute_add,ea,Option.bind_some]
    exact eb'
  · change b.indices 1611=h
    simpa only [half_count] using hCount
  · exact mb.trans (run_memory halfAssignments {s with pc:=0})
  · exact rb.trans (run_reals halfAssignments {s with pc:=0})
  · intro i his
    change b.indices i=s.indices i
    rw [ib i (by omega) (by omega) (by omega)]
    change (run halfAssignments {s with pc:=0}).indices i=s.indices i
    apply run_index_outside
    intro a ha
    have hw : ∀ a∈halfAssignments,destination a<1613 := by
      simp [halfAssignments,destination]
    have hd:=hw a ha
    omega

end NLAFFTClientBatchedCoreStoppedControl
