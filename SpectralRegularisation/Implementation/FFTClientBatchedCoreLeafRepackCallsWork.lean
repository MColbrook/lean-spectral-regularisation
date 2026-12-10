module

/- Attributed source port of BatchedCoreLeafRepackCallsWork; original pinned source SHA256 9a0f6516aa6abb1e02c44902d9b409f32996d6aab680024af9edce762a6cd9dc. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreLeafRepackPreparationWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreLeafRepackCalls
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreLeafRepackData
open NLAFFTClientBatchedCoreLeafRepackProgram NLAFFTClientBatchedCoreLeafRepackCode NLAFFTClientBatchedCoreLeafRepackCache
open NLAFFTClientBatchedCoreLeafRepackPreparation

theorem left_values (L : Layout) (s : MachineState) (h : Ready L s) :
    (run leftAssignments s).indices 0=leftRows L ∧
    (run leftAssignments s).indices 1=L.halfPrecision ∧
    (run leftAssignments s).indices 2=L.halfPrecision ∧
    (run leftAssignments s).indices 3=twicePrecision L ∧
    (run leftAssignments s).indices 15=L.left ∧
    (run leftAssignments s).indices 16=leftDestination L := by
  simp [leftAssignments,run,applyAssignment,destination,value,h.leftRows_eq,h.width_eq,
    h.leftDestination_eq,h.root.precision_eq,h.root.left_eq,h.root.zero_eq]

theorem right_values (L : Layout) (s : MachineState) (h : Ready L s) :
    (run rightAssignments s).indices 0=rightRows L ∧
    (run rightAssignments s).indices 1=L.halfPrecision ∧
    (run rightAssignments s).indices 2=L.halfPrecision ∧
    (run rightAssignments s).indices 3=twicePrecision L ∧
    (run rightAssignments s).indices 15=L.right ∧
    (run rightAssignments s).indices 16=rightDestination L := by
  simp [rightAssignments,run,applyAssignment,destination,value,h.rightRows_eq,h.width_eq,
    h.rightDestination_eq,h.root.precision_eq,h.root.right_eq,h.root.zero_eq]

theorem copy_execute (L : Layout) (rows source output b next : ℕ) (hb : b<8)
    (hBlock : block b=call b next NLAStridedRowCopyProgram.rowCopyProgram)
    (hBefore : source+rows*(2*L.halfPrecision)≤output)
    (s : MachineState) (hpc : s.pc=address b) (h : Ready L s)
    (hR : s.indices 0=rows) (hC : s.indices 1=L.halfPrecision)
    (hS : s.indices 2=L.halfPrecision) (hD : s.indices 3=twicePrecision L)
    (hSource : s.indices 15=source) (hOutput : s.indices 16=output) :
    ∃ ticks t,execute repackProgram ticks s=some t ∧ t.pc=address next ∧ Ready L t ∧
      ticks≤rows*(12*L.halfPrecision+16)+26 ∧
      NLAStridedRowCopyData.Copied s.memory t.memory L.halfPrecision (twicePrecision L) source output rows L.halfPrecision ∧
      (∀ z,z<output ∨ output+rows*(2*twicePrecision L)≤z → t.memory z=s.memory z) ∧
      (∀ i,25200 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨ticks,u,he,hh,_,ht,hu,_,_,_,_,hm,hi,hr⟩:=
    NLAStridedRowCopyExecution.rowCopyProgram_correct rows L.halfPrecision L.halfPrecision (twicePrecision L)
      source output initial rfl hR hC hS hD hSource hOutput (by rfl) (by dsimp only [twicePrecision];omega) (Or.inl hBefore)
  have he':=execute_call b next _ hb hBlock s u hpc ticks he hh
  refine ⟨ticks+1,callResult b next u,he',rfl,?_,Nat.add_le_add_right ht 1,hu,hm,?_,hr⟩
  · apply ready_transfer L initial _ (ready_transfer L s initial h (fun _ _ => rfl))
    intro i his
    exact hi i (by omega)
  · intro i his
    exact hi i (by omega)

theorem left_execute (L : Layout) (hBefore : L.left+leftRows L*(2*L.halfPrecision)≤leftDestination L)
    (s : MachineState) (hpc : s.pc=address 2) (h : Ready L s) :
    ∃ ticks t,execute repackProgram ticks s=some t ∧ t.pc=address 4 ∧ Ready L t ∧
      ticks≤leftRows L*(12*L.halfPrecision+16)+33 ∧
      NLAStridedRowCopyData.Copied s.memory t.memory L.halfPrecision (twicePrecision L)
        L.left (leftDestination L) (leftRows L) L.halfPrecision ∧
      (∀ z,z<leftDestination L ∨ rightDestination L≤z → t.memory z=s.memory z) ∧
      (∀ i,25200 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨a,ea,pa,ha,ma,ra,it,ia⟩:=arguments_execute L leftAssignments 2 3 (by decide) rfl
    (by simp [leftAssignments,destination]) s hpc h
  change execute repackProgram 7 s=some a at ea
  have h0 : Ready L {s with pc:=0} :=ready_transfer L s _ h (fun _ _ => rfl)
  have hv:=left_values L _ h0
  obtain ⟨tc,t,et,pt,ht,ct,ut,mt,xt,rt⟩:=copy_execute L (leftRows L) L.left (leftDestination L) 3 4
    (by decide) rfl hBefore a pa ha (by simpa only [it] using hv.1)
    (by simpa only [it] using hv.2.1) (by simpa only [it] using hv.2.2.1)
    (by simpa only [it] using hv.2.2.2.1) (by simpa only [it] using hv.2.2.2.2.1)
    (by simpa only [it] using hv.2.2.2.2.2)
  refine ⟨7+tc,t,?_,pt,ht,by omega,?_,?_,?_,?_⟩
  · rw [execute_add,ea,Option.bind_some]
    exact et
  · simpa only [ma] using ut
  · intro z hz
    exact (mt z (by simpa only [left_destination_end] using hz)).trans (congrFun ma z)
  · intro i hi
    exact (xt i hi).trans (ia i hi)
  · intro i hi
    exact (rt i hi).trans (congrFun ra i)

theorem right_execute (L : Layout) (hBefore : L.right+rightRows L*(2*L.halfPrecision)≤rightDestination L)
    (s : MachineState) (hpc : s.pc=address 4) (h : Ready L s) :
    ∃ ticks t,execute repackProgram ticks s=some t ∧ t.pc=address 6 ∧ Ready L t ∧
      ticks≤rightRows L*(12*L.halfPrecision+16)+33 ∧
      NLAStridedRowCopyData.Copied s.memory t.memory L.halfPrecision (twicePrecision L)
        L.right (rightDestination L) (rightRows L) L.halfPrecision ∧
      (∀ z,z<rightDestination L ∨ rightDestination L+rightRows L*(2*twicePrecision L)≤z → t.memory z=s.memory z) ∧
      (∀ i,25200 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨a,ea,pa,ha,ma,ra,it,ia⟩:=arguments_execute L rightAssignments 4 5 (by decide) rfl
    (by simp [rightAssignments,destination]) s hpc h
  change execute repackProgram 7 s=some a at ea
  have h0 : Ready L {s with pc:=0} :=ready_transfer L s _ h (fun _ _ => rfl)
  have hv:=right_values L _ h0
  obtain ⟨tc,t,et,pt,ht,ct,ut,mt,xt,rt⟩:=copy_execute L (rightRows L) L.right (rightDestination L) 5 6
    (by decide) rfl hBefore a pa ha (by simpa only [it] using hv.1)
    (by simpa only [it] using hv.2.1) (by simpa only [it] using hv.2.2.1)
    (by simpa only [it] using hv.2.2.2.1) (by simpa only [it] using hv.2.2.2.2.1)
    (by simpa only [it] using hv.2.2.2.2.2)
  refine ⟨7+tc,t,?_,pt,ht,by omega,?_,?_,?_,?_⟩
  · rw [execute_add,ea,Option.bind_some]
    exact et
  · simpa only [ma] using ut
  · intro z hz
    exact (mt z hz).trans (congrFun ma z)
  · intro i hi
    exact (xt i hi).trans (ia i hi)
  · intro i hi
    exact (rt i hi).trans (congrFun ra i)

end NLAFFTClientBatchedCoreLeafRepackCalls
