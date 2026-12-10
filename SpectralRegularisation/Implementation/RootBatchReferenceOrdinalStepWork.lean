module

public import SpectralRegularisation.Implementation.RootBatchReferenceCountedGroupsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.GroupDriver
def writeOrdinal:Program:=[.indexAdd 190545 190544 181220 1,.write 190545 190545 2,
  .literal 190546 1 3,.add 190545 190545 190546 4,.halt]
def ordinalResult (a:MachineState):MachineState:=
  let ptr:=a.indices 190544+a.indices 181220
  {a with pc:=4,indices:=Function.update a.indices 190545 ptr,memory:=Function.update a.memory ptr (a.registers 190545),registers:=Function.update (Function.update a.registers 190546 1) 190545 (a.registers 190545+1)}
theorem write_ordinal (a:MachineState) (pc:a.pc=0):
    ∃ f,execute writeOrdinal 4 a=some f ∧ Halted writeOrdinal f ∧
      f.memory=Function.update a.memory (a.indices 190544+a.indices 181220) (a.registers 190545) ∧
      f.registers 190545=a.registers 190545+1 ∧ (∀ k,k≠190545 → f.indices k=a.indices k) ∧
      ∀ k,k≠190545 → k≠190546 → f.registers k=a.registers k:=by
  refine ⟨ordinalResult a,?_,rfl,rfl,?_,?_,?_⟩
  · simp [writeOrdinal,execute,step,pc,ordinalResult,Function.update_apply]
  · simp [ordinalResult]
  · intro k ne;simp [ordinalResult,Function.update_apply,ne]
  · intro k ne1 ne2;simp [ordinalResult,Function.update_apply,ne1,ne2]
structure OrdinalPrefix (N B:ℕ) (a:MachineState) (j:ℕ) (s:MachineState):Prop where
  counter:s.registers 190545=(j:ℝ)
  words:∀ i,i<j → s.memory (B+i)=(i:ℝ)
  outside:∀ k,k<B ∨ B+j≤k → s.memory k=a.memory k
  ix:∀ k,k∉[181220,183048,190545] → s.indices k=a.indices k
  rx:∀ k,k≠190545 → k≠190546 → s.registers k=a.registers k
theorem ordinal_step (N B:ℕ) (a:MachineState) (base:a.indices 190544=B):
    StepContract writeOrdinal N (OrdinalPrefix N B a) (fun _=>4):=by
  intro j cap s atJ hist
  obtain ⟨f,ex,hf,put,tally,ix,rx⟩:=write_ordinal s atJ.pc
  rw [atJ.number,hist.counter,(hist.ix 190544 (by decide)).trans base] at put
  refine ⟨4,f,ex,hf,(ix 181220 (by decide)).trans atJ.number,(ix 180012 (by decide)).trans atJ.count,
    (ix 183048 (by decide)).trans atJ.one,?_,le_rfl⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · change f.registers 190545=_;rw [tally,hist.counter];push_cast;ring
  · intro i hi;change f.memory (B+i)=_;rw [put]
    rcases Nat.eq_or_lt_of_le (show i≤j by omega) with eq|lt
    · subst i;exact Function.update_self _ _ _
    · rw [Function.update_of_ne (show B+i≠B+j by omega)];exact hist.words i lt
  · intro k out;change f.memory k=_;rw [put,Function.update_of_ne (show k≠B+j by omega)];exact hist.outside k (by omega)
  · intro k ok;simp at ok
    simpa only [afterGroup,Function.update_of_ne ok.1] using (ix k ok.2.2).trans (hist.ix k (by simp [ok]))
  · intro k q r;exact (rx k q r).trans (hist.rx k q r)
end NLARootBatch.MomentGeometry
end
