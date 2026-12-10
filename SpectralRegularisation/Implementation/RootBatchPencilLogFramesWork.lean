module

public import SpectralRegularisation.Implementation.RootBatchPencilReadyFromLogWork
public import SpectralRegularisation.Implementation.RootBatchGeneralRecordedGainWork

@[expose] public section

/-! The retained matrix, direction data and signed tables before the
packing execution are still the data consumed by the phase caller. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log.Pack
open DeterministicSpectralRegularisation NLARootBatch.Log NLAFFTClientReferenceCauchyPencilCharpolyValues

theorem MemoryFrame.directions {N : ℕ} {a f : MachineState} (fr : MemoryFrame a f)
    (live : InputSpan N (a.indices 31) a) :
    (inputTerm N f).a=(inputTerm N a).a ∧ (inputTerm N f).b=(inputTerm N a).b ∧
    (inputTerm N f).u0=(inputTerm N a).u0 ∧ (inputTerm N f).v0=(inputTerm N a).v0 := by
  refine ⟨?_,?_,?_,?_⟩
  · funext i;unfold inputTerm;rw [fr.ix 130803 (by decide) (by decide) (by decide)]
    exact read_before _ _ fr.mem live.a i
  · funext i;unfold inputTerm;rw [fr.ix 130804 (by decide) (by decide) (by decide)]
    exact read_before _ _ fr.mem live.b i
  · funext i;unfold inputTerm;rw [fr.ix 130805 (by decide) (by decide) (by decide)]
    exact fr.mem _ (by have:=live.u;have:=i.isLt;omega)
  · funext i;unfold inputTerm;rw [fr.ix 130806 (by decide) (by decide) (by decide)]
    exact fr.mem _ (by have:=live.v;have:=i.isLt;omega)

theorem MemoryFrame.preserved_inputs {N top : ℕ} {a f : MachineState} (fr : MemoryFrame a f)
    (live : InputSpan N (a.indices 31) a) (lt : a.indices 31≤top) :
    InputSpan N top f := by
  exact ⟨by rw [fr.ix 130803 (by decide) (by decide) (by decide)];exact live.a.trans lt,
    by rw [fr.ix 130804 (by decide) (by decide) (by decide)];exact live.b.trans lt,
    by rw [fr.ix 130805 (by decide) (by decide) (by decide)];exact live.u.trans lt,
    by rw [fr.ix 130806 (by decide) (by decide) (by decide)];exact live.v.trans lt⟩

theorem MemoryFrame.preserved_apart {N address : ℕ} {a f : MachineState} (fr : MemoryFrame a f)
    (away : SourcesAway N address a) : SourcesAway N address f := by
  obtain ⟨l,r,u,v⟩:=away
  exact ⟨by rwa [fr.ix 130803 (by decide) (by decide) (by decide)],
    by rwa [fr.ix 130804 (by decide) (by decide) (by decide)],
    by rwa [fr.ix 130805 (by decide) (by decide) (by decide)],
    by rwa [fr.ix 130806 (by decide) (by decide) (by decide)]⟩

theorem MemoryFrame.seed {N k B : ℕ} {a f : MachineState} (fr : MemoryFrame a f)
    (live : recordBase N B (k+1)≤a.indices 31) :
    storedTerm N B f.memory=storedTerm N B a.memory := by
  have v:=old_record_frame f.memory a.memory fr.mem live (show 0<k+1 by omega)
  simpa only [recordBase,Nat.mul_zero,Nat.add_zero] using v

end NLARootBatch.Log.Pack
end
