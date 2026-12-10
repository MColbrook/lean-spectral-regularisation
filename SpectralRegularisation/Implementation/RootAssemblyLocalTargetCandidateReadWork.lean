module

public import SpectralRegularisation.Implementation.RootBatchReferenceCandidateBitControlWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetBlockWordsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 14000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLABalancedRecoveryStageSequence
def readAxisCandidate := sequenceProgram readCandidate candidateBitControl
theorem read_axis_candidate {k T h:ℕ} (x:Fin k→ℂ)(z:ℂ)(I:GridKey)(a:MachineState)(pc:a.pc=0)
    (stored:StoredCandidate x z T h I (a.indices 191400+4*a.indices 191401) a.memory):
    ∃t f l u bit,execute readAxisCandidate t a=some f ∧ Halted readAxisCandidate f ∧
      t≤31+11*Nat.clog 2 (k+1) ∧ LocatedRange x h I l u ∧ (bit=1 ↔ I∈acceptedKeys x z T h) ∧
      (bit=0 ∨ bit=1) ∧ (bit=1 → l<k) ∧ f.indices 185241=l ∧ f.indices 191409=bit ∧
      f.memory=a.memory ∧ (∀ j,5≤j → j∉[185240,185241,185242,191402,191403,191404,191405,191406,191408,191409] →
        f.indices j=a.indices j) ∧ ∀ j,4≤j → j∉[191407,190440,190441,191408] → f.registers j=a.registers j:=by
  obtain ⟨l,u,bit,range,accepted,binary,record⟩:=stored
  obtain ⟨t,b,run,hb,price,first,tag,_,_,bm,bi,br⟩:=read_candidate_record I l bit k a pc (range.ordered.trans range.cap) record
  let c:MachineState:={b with pc:=0}
  obtain ⟨f,step,hf,_,on,fm,fi,fr⟩:=candidate_bit_control bit c rfl tag binary
  refine ⟨_,_,l,u,bit,execute_sequence _ _ _ _ _ _ _ run hb step,halted_sequence _ _ _ hf,
    by change t+1+4≤_;omega,range,accepted,binary,?_,(fi _ (by decide) (by decide)).trans first,on,fm.trans bm,?_,?_⟩
  · intro one;obtain ⟨i,hi,eq⟩:=Finset.mem_image.mp (accepted.mp one)
    exact lt_of_lt_of_le (range.occupied.mpr ⟨i,eq⟩) range.cap
  · intro j lower safe;simp at safe
    exact (fi _ (by tauto) (by tauto)).trans (bi j lower (by simp;tauto))
  · intro j lower safe;simp at safe
    exact (fr _ (by tauto)).trans (br j lower (by simp;tauto))
end NLARootBatch.LocalTarget
end
