module

/- Attributed source port of BatchedCoreCrossPackingControlWork; original pinned source SHA256 11dc9f7d0a2bb29088677b63ac7f137b1723c754b5e43b8235ba096d01f97180. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreCrossPackingDataWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreCrossPackingControl
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedCoreCrossPackingProgram NLAFFTClientBatchedCoreCrossPackingData

theorem setup_execute (a b g h vs ws vo wo : ℕ) (s : MachineState) (hpc : s.pc=0)
    (ha : s.indices 0=a) (hb : s.indices 1=b) (hg : s.indices 2=g) (hh : s.indices 3=h)
    (hvs : s.indices 15=vs) (hws : s.indices 16=ws)
    (hvo : s.indices 17=vo) (hwo : s.indices 18=wo) :
    ∃ t, execute packingProgram 17 s=some t ∧ t.pc=address 1 ∧
      Cached a b g h vs ws vo wo t ∧ t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i, 12600 ≤ i → t.indices i=s.indices i) := by
  let initial : MachineState := {s with pc:=0}
  let u := run setupAssignments initial
  obtain ⟨he,hh',hp⟩ := program_correct setupAssignments initial rfl
  have hStart : s.pc=address 0 := by simpa [address] using hpc
  have hExec := execute_call 0 1 (NLANaturalIndexCode.program setupAssignments)
    (by decide) rfl s u hStart setupAssignments.length he hh'
  refine ⟨callResult 0 1 u,by simpa [setupAssignments] using hExec,rfl,?_,
    run_memory setupAssignments initial,run_reals setupAssignments initial,?_⟩
  · rcases setup_cached a b g h vs ws vo wo initial ha hb hg hh hvs hws hvo hwo with
      ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩
    exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩
  · intro i hi
    change (run setupAssignments initial).indices i=s.indices i
    apply run_index_outside
    simp only [setupAssignments,List.mem_cons,List.not_mem_nil,or_false]
    intro e he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [destination] <;> omega

theorem copy_ready (a b g h vs ws vo wo : ℕ) (s : MachineState)
    (hc : Cached a b g h vs ws vo wo s) :
    let t := run copyAssignments {s with pc:=0}
    t.indices 0=4*h*(a*g) ∧ t.indices 15=vs ∧ t.indices 16=vo := by
  simp [copyAssignments,run,applyAssignment,destination,value,hc.vWords,hc.vSource,hc.vOutput,hc.zero]

theorem swap_ready (a b g h vs ws vo wo : ℕ) (s : MachineState)
    (hc : Cached a b g h vs ws vo wo s) :
    let t := run swapAssignments {s with pc:=0}
    t.indices 0=b*g ∧ t.indices 1=h ∧ t.indices 15=ws ∧ t.indices 16=wo := by
  simp [swapAssignments,run,applyAssignment,destination,value,hc.wEntries,hc.half,hc.wSource,hc.wOutput,hc.zero]

theorem return_ready (a b g h vs ws vo wo : ℕ) (s : MachineState)
    (hc : Cached a b g h vs ws vo wo s) :
    let t := run returnAssignments {s with pc:=0}
    t.indices 0=a ∧ t.indices 1=b ∧ t.indices 2=2*g ∧ t.indices 3=h ∧
      t.indices 15=vo ∧ t.indices 16=wo := by
  simp [returnAssignments,run,applyAssignment,destination,value,hc.rowsV,hc.rowsW,hc.doubledChannels,
    hc.half,hc.vOutput,hc.wOutput,hc.zero]

end NLAFFTClientBatchedCoreCrossPackingControl
