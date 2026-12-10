module

/- Attributed source port of BatchedCoreLeafBatchCallsWork; original pinned source SHA256 0aea5f97415182b1bba660f8d79bbbcc809c2aaaae4ba3910644f52858857475. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreLeafBatchPreparationWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreLeafBatchCalls
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreLeafBatchData
open NLAFFTClientBatchedCoreLeafBatchProgram NLAFFTClientBatchedCoreLeafBatchCode NLAFFTClientBatchedCoreLeafBatchCache
open NLAFFTClientBatchedCoreLeafBatchPreparation NLAFFTClientBatchedCoreLeafSourceAlgebra
variable {q R : ℕ}

theorem input_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (L : Layout) (start : ℕ) (s : MachineState) (hpc : s.pc=address K scheme 5)
    (h : BatchReady L start s) :
    ∃ t,execute (leafBatchProgram K scheme) 16 s=some t ∧ t.pc=address K scheme 6 ∧
      BatchReady L start t ∧ Inputs (batchLayout L start (batchCount L start)) t ∧
      t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i, 24200 ≤ i → t.indices i=s.indices i) := by
  obtain ⟨t,he,hp,_,hm,hr,hi,hh⟩:=assignments_execute K scheme L inputAssignments 5 6
    (by decide) rfl (by simp [inputAssignments,destination]) (by simp [inputAssignments,destination]) s hpc h.cached
  have hs : BatchReady L start {s with pc:=0} :=batch_transfer L start s _ h (fun _ _ => rfl)
  have ht:=batch_run L start inputAssignments {s with pc:=0} hs (by simp [inputAssignments,destination])
  have hv:=input_values L start {s with pc:=0} hs
  refine ⟨t,he,hp,batch_transfer L start _ t ht (fun i _ => congrFun hi i),?_,hm,hr,hh⟩
  constructor <;> simp only [hi]
  · exact hv.order_eq
  · exact hv.alpha_eq
  · exact hv.beta_eq
  · exact hv.channels_eq
  · exact hv.precision_eq
  · exact hv.weightCount_eq
  · exact hv.outputCount_eq
  · exact hv.shift_eq
  · exact hv.mode_eq
  · exact hv.weights_eq
  · exact hv.left_eq
  · exact hv.right_eq
  · exact hv.output_eq
  · exact hv.buffer_eq
  · exact hv.arena_eq

theorem core_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (hK : 32≤K) (hq : 2≤q)
    (L : Layout) (start : ℕ) (v : RootValid L) (hs : start≤L.beta)
    (s : MachineState) (hpc : s.pc=address K scheme 6) (h : BatchReady L start s)
    (hi : Inputs (batchLayout L start (batchCount L start)) s) :
    ∃ ticks t,execute (leafBatchProgram K scheme) ticks s=some t ∧ t.pc=address K scheme 7 ∧
      BatchReady L start t ∧
      ticks≤NLAFFTClientBatchedCoreTwoProductExecution.executionClock K q R (batchLayout L start (batchCount L start))+1 ∧
      (∀ col : Fin (batchCount L start),∀ k<L.outputCount,
        NLAFFTClientBatchedPolynomialJoinGeometry.outputValue (joinLayout (batchLayout L start (batchCount L start))) t.memory col.val k=
          NLAFFTClientBatchedPolynomialJoinGeometry.outputValue (joinLayout (batchLayout L start (batchCount L start))) s.memory col.val k+
            (sourceLeaf (batchLayout L start (batchCount L start)) s.memory col).coeff k) ∧
      (∀ z,z<L.buffer → t.memory z=s.memory z) ∧
      NLAFFTClientBatchedCoreTwoProductFrame.MemoryFrame K q R (batchLayout L start (batchCount L start)) s.memory t.memory ∧
      (∀ i, 24200 ≤ i → t.indices i=s.indices i) ∧ (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  let initial : MachineState:={s with pc:=0}
  have hi0 : Inputs (batchLayout L start (batchCount L start)) initial :=
    ⟨hi.order_eq,hi.alpha_eq,hi.beta_eq,hi.channels_eq,hi.precision_eq,hi.weightCount_eq,
      hi.outputCount_eq,hi.shift_eq,hi.mode_eq,hi.weights_eq,hi.left_eq,hi.right_eq,
      hi.output_eq,hi.buffer_eq,hi.arena_eq⟩
  have hv:=batch_valid L start (batchCount L start) v (count_bounds L start).1 (count_cropped L start hs)
  have ho:=batch_accumulator_before L start (batchCount L start) v (count_cropped L start hs)
  obtain ⟨ticks,u,he,hh,hp,_,ht,_,hu,hm,hf,hi',hr⟩:=
    NLAFFTClientBatchedCoreLeafSourceExecution.leafProgram_source_correct K scheme hK hq
      (batchLayout L start (batchCount L start)) (by simp [batchLayout]) initial rfl hi0 hv ho
  have he':=execute_call K scheme 6 7 _ (by decide) rfl s u hpc ticks he hh
  refine ⟨ticks+1,callResult K scheme 6 7 u,he',rfl,?_,Nat.add_le_add_right ht 1,hu,hm,hf,?_,hr⟩
  · apply batch_transfer L start initial _
      (batch_transfer L start s initial h (fun _ _ => rfl))
    intro i hi
    exact hi' i (by omega)
  · intro i hi
    exact hi' i (by omega)

theorem advance_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (L : Layout) (start : ℕ) (s : MachineState) (hpc : s.pc=address K scheme 7)
    (h : BatchReady L start s) :
    ∃ t,execute (leafBatchProgram K scheme) 2 s=some t ∧ t.pc=address K scheme 8 ∧
      Cached L t ∧ t.indices 24100=start+batchCount L start ∧
      t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i, 24200 ≤ i → t.indices i=s.indices i) := by
  obtain ⟨t,he,hp,hc,hm,hr,hi,hh⟩:=assignments_execute K scheme L advanceAssignments 7 8
    (by decide) rfl (by simp [advanceAssignments,destination]) (by simp [advanceAssignments,destination]) s hpc h.cached
  refine ⟨t,he,hp,hc,?_,hm,hr,hh⟩
  simp [hi,advanceAssignments,run,applyAssignment,destination,value,h.start_eq,h.count_eq]

end NLAFFTClientBatchedCoreLeafBatchCalls
