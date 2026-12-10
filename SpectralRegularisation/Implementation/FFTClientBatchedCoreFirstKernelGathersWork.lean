module

/- Attributed source port of BatchedCoreFirstKernelGathersWork; original pinned source SHA256 6ae17d04c94d83ac60322e5b78d028f2473a44582216d6bcdf86c2cf324e0346. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreFirstKernelWindowCallWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreTwoProductWindowGeometryWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreFirstKernelGathers
open NLAFFTClientBatchedCoreFirstKernelCode
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedCoreTwoProductProgram NLAFFTClientBatchedCoreTwoProductData
open NLAFFTClientBatchedCoreTwoProductBuffers NLAFFTClientBatchedCoreTwoProductArguments
open NLAFFTClientBatchedCoreTwoProductGeometry NLAFFTClientBatchedCoreFirstKernelWindowCall
open NLABatchedCoreTwoProductWindowReference NLAFFTClientBatchedCoreTwoProductWindowGeometry
variable {q R : ℕ}

theorem gathers_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (L : Layout) (s : MachineState) (hpc : s.pc=address K scheme 7) (h : Ready L s)
    (hWeights : sourceReadEnd (weightLayout L) ≤ L.buffer)
    (hLeft : sourceReadEnd (leftLayout L) ≤ L.buffer)
    (hRight : sourceReadEnd (rightLayout L) ≤ L.buffer) :
    ∃ ticks t, execute (firstKernelProgram K scheme) ticks s=some t ∧
      t.pc=address K scheme 13 ∧ Ready L t ∧
      ticks ≤ windowClock (weightLayout L)+windowClock (leftLayout L)+windowClock (rightLayout L)+48 ∧
      NLABatchedPolynomialWindowData.Completed (weightLayout L) t.memory s.memory ((weightLayout L).outRows*(weightLayout L).outCols) ∧
      NLABatchedPolynomialWindowData.Completed (leftLayout L) t.memory s.memory ((leftLayout L).outRows*(leftLayout L).outCols) ∧
      NLABatchedPolynomialWindowData.Completed (rightLayout L) t.memory s.memory ((rightLayout L).outRows*(rightLayout L).outCols) ∧
      (∀ z, z<L.buffer → t.memory z=s.memory z) ∧
      (∀ i, 18200 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) ∧
      (∀ z, firstBase L ≤ z → t.memory z=s.memory z) := by
  have bo:=buffer_order L
  have hbW : L.buffer ≤ weightBase L := bo.1
  have hbV : L.buffer ≤ leftBase L := hbW.trans bo.2.1
  have hbR : L.buffer ≤ rightBase L := hbV.trans bo.2.2.1
  have hWB : (weightLayout L).source+2*((weightLayout L).sourceRows*(weightLayout L).rowStride+
      (weightLayout L).sourceCols*(weightLayout L).colStride+(weightLayout L).sourceCount) ≤ (weightLayout L).output := hWeights.trans hbW
  have hVB : (leftLayout L).source+2*((leftLayout L).sourceRows*(leftLayout L).rowStride+
      (leftLayout L).sourceCols*(leftLayout L).colStride+(leftLayout L).sourceCount) ≤ (leftLayout L).output := hLeft.trans hbV
  have hRB : (rightLayout L).source+2*((rightLayout L).sourceRows*(rightLayout L).rowStride+
      (rightLayout L).sourceCols*(rightLayout L).colStride+(rightLayout L).sourceCount) ≤ (rightLayout L).output := hRight.trans hbR
  obtain ⟨tw,b,ew,pw,rw,cw,uW,mw,iw,xw⟩:=window_call K scheme L (weightLayout L)
    weightAssignments 7 8 9 (by decide) (by decide) rfl rfl
    (by simp [weightAssignments,destination]) (weight_ready L) hWB (window_shift_bounds L).1 s hpc h
  obtain ⟨tv,c,ev,pv,rv,cv,uV,mv,iv,xv⟩:=window_call K scheme L (leftLayout L)
    leftAssignments 9 10 11 (by decide) (by decide) rfl rfl
    (by simp [leftAssignments,destination]) (left_ready L) hVB (window_shift_bounds L).2.1 b pw rw
  obtain ⟨tr,d,er,pr,rr,cr,uR,mr,ir,xr⟩:=window_call K scheme L (rightLayout L)
    rightAssignments 11 12 13 (by decide) (by decide) rfl rfl
    (by simp [rightAssignments,destination]) (right_ready L) hRB (window_shift_bounds L).2.2 c pv rv
  have prefixB : ∀ z, z<L.buffer → b.memory z=s.memory z := by
    intro z hz
    exact mw z (Or.inl (lt_of_lt_of_le hz hbW))
  have prefixC : ∀ z, z<L.buffer → c.memory z=s.memory z := by
    intro z hz
    exact (mv z (Or.inl (lt_of_lt_of_le hz hbV))).trans (prefixB z hz)
  have vOriginal:=completed_initial_prefix (leftLayout L) L.buffer _ s.memory b.memory c.memory uV hLeft prefixB
  have rOriginal:=completed_initial_prefix (rightLayout L) L.buffer _ s.memory c.memory d.memory uR hRight prefixC
  have wAtC : NLABatchedPolynomialWindowData.Completed (weightLayout L) c.memory s.memory
      ((weightLayout L).outRows*(weightLayout L).outCols) := by
    apply completed_output_frame _ _ _ b.memory c.memory uW
    intro z _ hz
    rw [weight_end L] at hz
    exact mv z (Or.inl hz)
  have wAtD : NLABatchedPolynomialWindowData.Completed (weightLayout L) d.memory s.memory
      ((weightLayout L).outRows*(weightLayout L).outCols) := by
    apply completed_output_frame _ _ _ c.memory d.memory wAtC
    intro z _ hz
    rw [weight_end L] at hz
    exact mr z (Or.inl (lt_of_lt_of_le hz bo.2.2.1))
  have vAtD : NLABatchedPolynomialWindowData.Completed (leftLayout L) d.memory s.memory
      ((leftLayout L).outRows*(leftLayout L).outCols) := by
    apply completed_output_frame _ _ _ c.memory d.memory vOriginal
    intro z _ hz
    rw [left_end L] at hz
    exact mr z (Or.inl hz)
  have he : execute (firstKernelProgram K scheme) (tw+tv+tr) s=some d := by
    rw [execute_add,execute_add,ew,Option.bind_some,ev,Option.bind_some]
    exact er
  have hc : tw+tv+tr ≤ windowClock (weightLayout L)+windowClock (leftLayout L)+windowClock (rightLayout L)+48 := by
    simp only [weightAssignments,leftAssignments,rightAssignments,List.length_cons,List.length_nil] at cw cv cr
    omega
  refine ⟨_,d,he,pr,rr,hc,wAtD,vAtD,rOriginal,?_,?_,?_,?_⟩
  · intro z hz
    exact (mr z (Or.inl (lt_of_lt_of_le hz hbR))).trans (prefixC z hz)
  · intro i hi
    exact (ir i hi).trans ((iv i hi).trans (iw i hi))
  · intro i hi
    exact (xr i hi).trans ((xv i hi).trans (xw i hi))
  · intro z hz
    have wEnd : (weightLayout L).output+2*(weightLayout L).outCount*((weightLayout L).outRows*(weightLayout L).outCols) ≤ z := by
      rw [weight_end L]
      exact bo.2.2.1.trans (bo.2.2.2.1.trans hz)
    have vEnd : (leftLayout L).output+2*(leftLayout L).outCount*((leftLayout L).outRows*(leftLayout L).outCols) ≤ z := by
      rw [left_end L]
      exact bo.2.2.2.1.trans hz
    have rEnd:= (right_end L).trans hz
    exact (mr z (Or.inr rEnd)).trans ((mv z (Or.inr vEnd)).trans (mw z (Or.inr wEnd)))

end NLAFFTClientBatchedCoreFirstKernelGathers
