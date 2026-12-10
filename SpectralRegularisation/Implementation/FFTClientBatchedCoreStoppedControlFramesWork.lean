module

/- Attributed source port of BatchedCoreStoppedControlFramesWork; original pinned source SHA256 f03eb90fa86357ddeb2b1a3968bef412b6f050a3b4c78237fe4258e8a9cbcb26. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedArgumentsWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedControlWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreStoppedControlFrames
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreStoppedProgram NLAFFTClientBatchedCoreStoppedCode
open NLAFFTClientBatchedCoreStoppedData NLAFFTClientBatchedCoreStoppedCache NLAFFTClientBatchedCoreStoppedArguments
open NLAFFTClientBatchedCoreStoppedControl
variable {q R : ℕ}

theorem progress_high_frame (L : Layout) (level g N shift vs ws threshold : ℕ)
    (s t : MachineState) (hc : Progress L level g N shift vs ws s)
    (hb : threshold ≤ 26000) (hf : ∀ i,threshold ≤ i → t.indices i=s.indices i) :
    Progress L level g N shift vs ws t := by
  apply progress_transfer L level g N shift vs ws s t hc
  intro i hi
  have hAll : ∀ j∈cacheAddresses,26000 ≤ j := by simp [cacheAddresses]
  have hl : 26000 ≤ i := hAll i hi
  exact hf i (hb.trans hl)

theorem guard_progress (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (L : Layout) (level g N shift vs ws : ℕ) (s : MachineState)
    (hc : Progress L level g N shift vs ws s) :
    Progress L level g N shift vs ws (guardedState K scheme s) := by
  apply progress_transfer L level g N shift vs ws s _ hc
  intro i hi
  have hn : i≠26026 := by
    intro he
    have hNo : 26026∉cacheAddresses := by decide
    exact hNo (he ▸ hi)
  simp [guardedState,hn]

theorem guard_choice (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (L : Layout) (level g N shift vs ws : ℕ) (s : MachineState)
    (hp : s.pc=address K scheme 1) (hc : Progress L level g N shift vs ws s) :
    ∃ t,execute (stoppedProgram K scheme) 2 s=some t ∧
      t.pc=(if 2*g<L.alpha then address K scheme 2 else address K scheme 9) ∧
      Progress L level g N shift vs ws t ∧ t.memory=s.memory ∧ t.registers=s.registers := by
  refine ⟨guardedState K scheme s,guard_execute K scheme s hp,?_,guard_progress K scheme L level g N shift vs ws s hc,rfl,rfl⟩
  simp only [guardedState,hc.channels_eq,hc.root.alpha_eq]

theorem setup_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (L : Layout) (level g N shift vs ws b next : ℕ) (args : List Assignment)
    (hb : b<12) (hBlock : block K scheme b=call K scheme b next (program args))
    (ha : args=halfAssignments ∨ args=lowerAssignments ∨ args=crossAssignments ∨ args=leafAssignments)
    (s : MachineState) (hp : s.pc=address K scheme b) (hc : Progress L level g N shift vs ws s) :
    ∃ t,execute (stoppedProgram K scheme) (args.length+1) s=some t ∧
      t.pc=address K scheme next ∧ Progress L level g N shift vs ws t ∧
      t.memory=s.memory ∧ t.registers=s.registers ∧
      t.indices=(run args {s with pc:=0}).indices := by
  let a:=run args {s with pc:=0}
  let t:=callResult K scheme b next a
  have hc0 : Progress L level g N shift vs ws {s with pc:=0} :=
    progress_transfer L level g N shift vs ws s _ hc (fun _ _=>rfl)
  refine ⟨t,assignments_execute K scheme b next args hb hBlock s hp,rfl,?_,
    run_memory args {s with pc:=0},run_reals args {s with pc:=0},rfl⟩
  exact progress_transfer L level g N shift vs ws a t
    (arguments_keep_progress L args level g N shift vs ws _ hc0 ha) (fun _ _=>rfl)

theorem lower_saved_half (h : ℕ) (s : MachineState) (hh : s.indices 1611=h)
    (hz : s.indices 26030=0) : (run lowerAssignments s).indices 26027=h := by
  simp [lowerAssignments,run,applyAssignment,destination,value,hh,hz]

theorem cross_keeps_saved_half (s : MachineState) :
    (run crossAssignments s).indices 26027=s.indices 26027 := by
  apply run_index_outside
  simp [crossAssignments,destination]

end NLAFFTClientBatchedCoreStoppedControlFrames
