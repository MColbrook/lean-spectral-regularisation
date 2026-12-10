module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedDirectoryFieldPortWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
  NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups

def loadGroupDirectory : Program := (sequenceProgram (directoryFieldTo 0 133024) (sequenceProgram (directoryFieldTo 1 133022) (sequenceProgram (directoryFieldTo 2 132702) (sequenceProgram (directoryFieldTo 3 133021) (sequenceProgram (directoryFieldTo 4 183010) (program groupAddress))))))

/-- Read the five integer-valued reals of the physical run record. Preserve
the immutable data and publish the actual address and index-valued fields. -/
theorem read_directory_words (a : MachineState) (pc : a.pc=0) (start size b height level : ℕ)
    (w0 : a.memory (a.indices 180013+5*a.indices 181220+0)=(start:ℝ))
    (w1 : a.memory (a.indices 180013+5*a.indices 181220+1)=(size:ℝ))
    (w2 : a.memory (a.indices 180013+5*a.indices 181220+2)=(b:ℝ))
    (w3 : a.memory (a.indices 180013+5*a.indices 181220+3)=(height:ℝ))
    (w4 : a.memory (a.indices 180013+5*a.indices 181220+4)=(level:ℝ)) :
    ∃ t f, execute loadGroupDirectory t a=some f ∧ Halted loadGroupDirectory f ∧
      f.indices 133005=a.indices 180013+5*a.indices 181220 ∧
      f.indices 133024=start ∧ f.indices 133022=size ∧ f.indices 132702=b ∧ f.indices 133021=height ∧ f.indices 183010=level ∧ f.memory=a.memory ∧
      (∀ (k : ℕ), 5 ≤ k → k∉[181221,181222,181223,181224,133005,133024,133022,132702,133021,183010] → f.indices k=a.indices k) ∧
      (∀ (k : ℕ), 4 ≤ k → f.registers k=a.registers k) ∧
      t≤110+11*(Nat.clog 2 (start+1)+Nat.clog 2 (size+1)+Nat.clog 2 (b+1)+Nat.clog 2 (height+1)+Nat.clog 2 (level+1)) := by
  obtain ⟨t0,f0,ex0,halt0,h0,cost0⟩ := save_directory_field 0 133024 start a pc w0
  let a1 : MachineState := {f0 with pc:=0}
  have mem1 : a1.memory=a.memory := h0.memory
  have dir1 : a1.indices 180013=a.indices 180013 := (h0.ports 180013 (by decide) (by decide) (by decide) (by decide) (by decide))
  have idx1 : a1.indices 181220=a.indices 181220 := (h0.ports 181220 (by decide) (by decide) (by decide) (by decide) (by decide))
  obtain ⟨t1,f1,ex1,halt1,h1,cost1⟩ := save_directory_field 1 133022 size a1 rfl (by rw [mem1,dir1,idx1];exact w1)
  let a2 : MachineState := {f1 with pc:=0}
  have mem2 : a2.memory=a.memory := h1.memory.trans mem1
  have dir2 : a2.indices 180013=a.indices 180013 := (h1.ports 180013 (by decide) (by decide) (by decide) (by decide) (by decide)).trans dir1
  have idx2 : a2.indices 181220=a.indices 181220 := (h1.ports 181220 (by decide) (by decide) (by decide) (by decide) (by decide)).trans idx1
  obtain ⟨t2,f2,ex2,halt2,h2,cost2⟩ := save_directory_field 2 132702 b a2 rfl (by rw [mem2,dir2,idx2];exact w2)
  let a3 : MachineState := {f2 with pc:=0}
  have mem3 : a3.memory=a.memory := h2.memory.trans mem2
  have dir3 : a3.indices 180013=a.indices 180013 := (h2.ports 180013 (by decide) (by decide) (by decide) (by decide) (by decide)).trans dir2
  have idx3 : a3.indices 181220=a.indices 181220 := (h2.ports 181220 (by decide) (by decide) (by decide) (by decide) (by decide)).trans idx2
  obtain ⟨t3,f3,ex3,halt3,h3,cost3⟩ := save_directory_field 3 133021 height a3 rfl (by rw [mem3,dir3,idx3];exact w3)
  let a4 : MachineState := {f3 with pc:=0}
  have mem4 : a4.memory=a.memory := h3.memory.trans mem3
  have dir4 : a4.indices 180013=a.indices 180013 := (h3.ports 180013 (by decide) (by decide) (by decide) (by decide) (by decide)).trans dir3
  have idx4 : a4.indices 181220=a.indices 181220 := (h3.ports 181220 (by decide) (by decide) (by decide) (by decide) (by decide)).trans idx3
  obtain ⟨t4,f4,ex4,halt4,h4,cost4⟩ := save_directory_field 4 183010 level a4 rfl (by rw [mem4,dir4,idx4];exact w4)
  let a5 : MachineState := {f4 with pc:=0}
  have mem5 : a5.memory=a.memory := h4.memory.trans mem4
  have dir5 : a5.indices 180013=a.indices 180013 := (h4.ports 180013 (by decide) (by decide) (by decide) (by decide) (by decide)).trans dir4
  have idx5 : a5.indices 181220=a.indices 181220 := (h4.ports 181220 (by decide) (by decide) (by decide) (by decide) (by decide)).trans idx4
  have prep:=program_correct groupAddress a5 rfl
  obtain ⟨addr,cm,cr,ci⟩:=group_address a5
  have tail5:=prep.1
  have stop5:=prep.2.1
  have tail4:=execute_sequence _ _ _ _ _ _ _ ex4 halt4 tail5
  have stop4:=halted_sequence (directoryFieldTo 4 183010) _ _ stop5
  have tail3:=execute_sequence _ _ _ _ _ _ _ ex3 halt3 tail4
  have stop3:=halted_sequence (directoryFieldTo 3 133021) _ _ stop4
  have tail2:=execute_sequence _ _ _ _ _ _ _ ex2 halt2 tail3
  have stop2:=halted_sequence (directoryFieldTo 2 132702) _ _ stop3
  have tail1:=execute_sequence _ _ _ _ _ _ _ ex1 halt1 tail2
  have stop1:=halted_sequence (directoryFieldTo 1 133022) _ _ stop2
  have tail0:=execute_sequence _ _ _ _ _ _ _ ex0 halt0 tail1
  have stop0:=halted_sequence (directoryFieldTo 0 133024) _ _ stop1
  refine ⟨_,_,tail0,stop0,?_,?_,?_,?_,?_,?_,cm.trans mem5,?_,?_,?_⟩
  · change (run groupAddress a5).indices 133005=_
    simpa only [dir5,idx5] using addr
  · exact (ci 133024 (by decide) (by decide)).trans ((h4.ports 133024 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((h3.ports 133024 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((h2.ports 133024 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((h1.ports 133024 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (h0.word)))))
  · exact (ci 133022 (by decide) (by decide)).trans ((h4.ports 133022 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((h3.ports 133022 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((h2.ports 133022 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (h1.word))))
  · exact (ci 132702 (by decide) (by decide)).trans ((h4.ports 132702 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((h3.ports 132702 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (h2.word)))
  · exact (ci 133021 (by decide) (by decide)).trans ((h4.ports 133021 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (h3.word))
  · exact (ci 183010 (by decide) (by decide)).trans (h4.word)
  · intro k large safe
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at safe
    exact (ci k (by tauto) (by tauto)).trans ((h4.ports k large (by tauto) (by tauto) (by tauto) (by tauto)).trans ((h3.ports k large (by tauto) (by tauto) (by tauto) (by tauto)).trans ((h2.ports k large (by tauto) (by tauto) (by tauto) (by tauto)).trans ((h1.ports k large (by tauto) (by tauto) (by tauto) (by tauto)).trans (h0.ports k large (by tauto) (by tauto) (by tauto) (by tauto))))))
  · intro k large
    exact (congrFun cr k).trans ((h4.reals k large).trans ((h3.reals k large).trans ((h2.reals k large).trans ((h1.reals k large).trans (h0.reals k large)))))
  · change t0+1+(t1+1+(t2+1+(t3+1+(t4+1+3))))≤_
    omega

theorem read_occupied_directory {n : ℕ} (levels : Fin n→ℕ) (g : Fin (groupCount levels))
    (a : MachineState) (pc : a.pc=0) (current : a.indices 181220=g.val)
    (row : StoredRun levels (a.indices 180013) g a.memory) :
    ∃ t f, execute loadGroupDirectory t a=some f ∧ Halted loadGroupDirectory f ∧
      f.indices 133005=a.indices 180013+5*g.val ∧ f.indices 133024=runStart levels g ∧
      f.indices 133022=groupSize levels g ∧ f.indices 132702=2^groupLevel levels g ∧
      f.indices 133021=height levels g ∧ f.indices 183010=groupLevel levels g ∧ f.memory=a.memory ∧
      (∀ (k : ℕ), 5 ≤ k → k∉[181221,181222,181223,181224,133005,133024,133022,132702,133021,183010] → f.indices k=a.indices k) ∧
      (∀ (k : ℕ), 4 ≤ k → f.registers k=a.registers k) ∧
      t≤110+11*(Nat.clog 2 (runStart levels g+1)+Nat.clog 2 (groupSize levels g+1)+
        Nat.clog 2 (2^groupLevel levels g+1)+Nat.clog 2 (height levels g+1)+Nat.clog 2 (groupLevel levels g+1)) := by
  obtain ⟨x,y,z,w,v⟩:=row
  simpa only [current] using read_directory_words a pc _ _ _ _ _
    (by simpa only [current,Nat.add_zero] using x) (by simpa only [current] using y)
    (by simpa only [current] using z) (by simpa only [current] using w) (by simpa only [current] using v)
end NLARootBatch.ReferenceTransport
end
