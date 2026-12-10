module

public import SpectralRegularisation.Implementation.RootBatchDirectoryIndexFieldsWork
public import SpectralRegularisation.Implementation.RootBatchDirectoryRealFieldsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode

/-- One record holds the thin rank, group size, bit count, U data, raw pole
and numerator addresses, H, triangular height, R data, and six real
precision constants. Target-specific pointers lie outside these slots. -/
def groupNaturalFields : List (ℕ×ℕ):=[
  (0,132700),(1,132701),(2,132702),(3,132707),(4,132708),(5,132709),(6,132710),
  (7,132751),(8,132754),(9,132780),(10,132810),(11,132811),(12,132812),(13,132813),(14,132814)]
def groupRealFields : List (ℕ×ℕ):=[(15,132730),(16,132731),(17,132732),(18,132733),(19,132734),(20,132817)]
def resetGroupCounter : List Assignment:=[.literal 132752 0,.literal 132758 1]
def fetchGroup :=sequenceProgram (decodeFields groupNaturalFields) (sequenceProgram (readRealFields groupRealFields) (program resetGroupCounter))

theorem fetch_group_fields (a : MachineState) (pc : a.pc=0) (q : ℕ→ℕ)
    (natural : ∀ x∈groupNaturalFields,a.memory (a.indices 133005+x.1)=(q x.1:ℝ)) :
    ∃ t f,execute fetchGroup t a=some f ∧ Halted fetchGroup f ∧ t≤(groupNaturalFields.map (fieldClock q)).sum+34 ∧
      (∀ x∈groupNaturalFields,f.indices x.2=q x.1) ∧
      (∀ x∈groupRealFields,f.registers x.2=a.memory (a.indices 133005+x.1)) ∧
      f.indices 132752=0 ∧ f.indices 132758=1 ∧ f.indices 31=a.indices 31 ∧ f.memory=a.memory ∧
      (∀ k,133000≤k → f.indices k=a.indices k) ∧
      (∀ k,132700≤k → k∉groupNaturalFields.map Prod.snd → k≠132752 → k≠132758 → f.indices k=a.indices k) ∧
      (∀ k,132700≤k → k∉groupRealFields.map Prod.snd → f.registers k=a.registers k) := by
  have ports : ∀ x∈groupNaturalFields,132700≤x.2 ∧ x.2≠133005:=by decide +kernel
  obtain ⟨t,g,dec,hh,delay,index,mem,unch,naturalRegs,ft⟩:=decode_directory_fields groupNaturalFields a pc q (by decide +kernel) ports natural
  let c:={g with pc:=0}
  obtain ⟨v,read,hr,words,still,ix,unread,vt⟩:=transfer_real_fields groupRealFields c rfl (by decide +kernel)
  let d:={v with pc:=0}
  obtain ⟨res,rr,_⟩:=NLANaturalIndexCode.program_correct resetGroupCounter d rfl
  let last:=run resetGroupCounter d
  have reset (k : ℕ) (h1 : k≠132752) (h2 : k≠132758) : last.indices k=v.indices k:=by
    simp [last,d,run,resetGroupCounter,applyAssignment,destination,value,Function.update_of_ne h1,Function.update_of_ne h2]
  have keep (k : ℕ) (hk : 132700≤k) (none : k∉groupNaturalFields.map Prod.snd) (h1 : k≠132752) (h2 : k≠132758) :
      last.indices k=a.indices k:=(reset k h1 h2).trans ((ix k hk).trans (unch k hk none))
  have high (k : ℕ) (hk : 133000≤k) : k∉groupNaturalFields.map Prod.snd:=by
    simp [groupNaturalFields];omega
  have address : c.indices 133005=a.indices 133005:=unch _ (by decide) (by decide +kernel)
  have mid:=execute_sequence _ _ _ _ _ _ _ read hr res
  have endhalt:=halted_sequence (readRealFields groupRealFields) (program resetGroupCounter) _ rr
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ dec hh mid,halted_sequence _ _ _ endhalt,?_,?_,?_,?_,?_,?_,?_,?_,keep,?_⟩
  · change t+1+(5*6+1+2)≤_;omega
  · intro x hx;have limits : ∀ z∈groupNaturalFields,z.2≠132752 ∧ z.2≠132758:=by decide +kernel
    exact (reset x.2 (limits x hx).1 (limits x hx).2).trans ((ix x.2 (ports x hx).1).trans (index x hx))
  · intro x hx;have val:=words x hx
    change last.registers x.2=_;rw [show last.registers=v.registers from run_reals _ _]
    simpa only [address,show c.memory=a.memory from mem] using val
  · change last.indices 132752=0;simp [last,run,resetGroupCounter,applyAssignment,destination,value]
  · change last.indices 132758=1;simp [last,run,resetGroupCounter,applyAssignment,destination,value]
  · exact (reset 31 (by decide) (by decide)).trans (vt.trans ft)
  · exact (run_memory _ _).trans (still.trans mem)
  · intro k hk;exact keep k (by omega) (high k hk) (by omega) (by omega)
  · intro k hk none;exact (congrFun (run_reals resetGroupCounter d) k).trans ((unread k none).trans (naturalRegs k hk))
end NLARootBatch.Packed
end
