module

public import SpectralRegularisation.Implementation.RootBatchReferenceThinActualRecordWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedOccupiedNumeratorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLARootBatch.Packed NLARootBatch.PrecisionGroups
  NLARootBatch.OccupiedGroups NLABalancedRecoveryStageSequence

def writeGroupThinRecord (left : Bool) := sequenceProgram loadGroupDirectory (publishThinGroup left)

theorem write_record_from_directory {n : ℕ} (lev : Fin n→ℕ) (g : Fin (groupCount lev)) (left : Bool)
    (a : MachineState) (pc : a.pc=0) (number : a.indices 181220=g.val)
    (row : StoredRun lev (a.indices 180013) g a.memory) (size : a.indices 132852=groupSize lev g) :
    ∃ t f, execute (writeGroupThinRecord left) t a=some f ∧ Halted (writeGroupThinRecord left) f ∧
      ThinRecord (descriptorPointer left a) (2^groupLevel lev g) (groupSize lev g) a f ∧
      t≤directoryReadPrice lev g+6*(2^groupLevel lev g)+3*groupSize lev g+103 := by
  obtain ⟨t,h,read,stop,_,_,_,bits,_,_,mem,ports,_,cost⟩:=read_occupied_directory lev g a pc number row
  let c:MachineState:={h with pc:=0}
  have size' : c.indices 132852=groupSize lev g:=(ports _ (by decide) (by decide)).trans size
  obtain ⟨f,write,done,data⟩:=publish_thin_group left c rfl _ _ bits size'
  have addr : descriptorPointer left c=descriptorPointer left a := by
    unfold descriptorPointer
    rw [show c.indices (descriptorBasePort left)=a.indices (descriptorBasePort left) from
      ports _ (by cases left <;> decide) (by cases left <;> decide)]
    rw [show c.indices 181220=a.indices 181220 from ports _ (by decide) (by decide)]
  rw [addr] at data
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ read stop write,halted_sequence _ _ _ done,⟨data.rank.trans ?_,?_,?_,
    data.poles.trans ?_,data.raw.trans ?_,data.thin.trans ?_,data.place,data.scale,?_,data.front.trans (ports _ (by decide) (by decide))⟩,?_⟩
  · exact congrArg (fun i:ℕ=>(i:ℝ)) (ports _ (by decide) (by decide))
  · intro side;exact (data.col side).trans (congrArg (fun i:ℕ=>(i:ℝ)) (ports _ (by cases side <;> decide) (by cases side <;> decide)))
  · intro side;exact (data.bias side).trans (congrArg (fun i:ℕ=>(i:ℝ)) (ports _ (by cases side <;> decide) (by cases side <;> decide)))
  · exact congrArg (fun i:ℕ=>(i:ℝ)) (ports _ (by decide) (by decide))
  · exact congrArg (fun i:ℕ=>(i:ℝ)) (ports _ (by decide) (by decide))
  · exact congrArg (fun i:ℕ=>(i:ℝ)) (ports _ (by decide) (by decide))
  · intro x hx;exact (data.frame x hx).trans (congrFun mem x)
  · change t≤directoryReadPrice lev g at cost
    omega
end NLARootBatch.ReferenceTransport
end
