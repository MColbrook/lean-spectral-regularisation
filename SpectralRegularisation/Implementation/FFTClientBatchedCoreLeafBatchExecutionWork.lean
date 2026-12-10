module

/- Attributed source port of BatchedCoreLeafBatchExecutionWork; original pinned source SHA256 bb2855b3327ac7e6e0a8a646e02c2a22465722cdd19d18670f907010a8d67d97. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreLeafBatchCallsWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreLeafBatchExecution
open DeterministicSpectralRegularisation
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreLeafBatchData
open NLAFFTClientBatchedCoreLeafBatchProgram NLAFFTClientBatchedCoreLeafBatchCode NLAFFTClientBatchedCoreLeafBatchCache
open NLAFFTClientBatchedCoreLeafBatchPreparation NLAFFTClientBatchedCoreLeafBatchCalls NLAFFTClientBatchedCoreLeafSourceAlgebra
variable {q R : ℕ}

def batchClock (K q R : ℕ) (L : Layout) (start : ℕ) : ℕ :=
  NLAFFTClientBatchedCoreTwoProductExecution.executionClock K q R (batchLayout L start (batchCount L start))+33

theorem leafBatchProgram_correct (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 32≤K) (hq : 2≤q) (L : Layout) (start : ℕ) (v : RootValid L) (hs : start≤L.beta)
    (s : MachineState) (hpc : s.pc=0) (hc : Cached L s) (hStart : s.indices 24100=start) :
    ∃ ticks t,execute (leafBatchProgram K scheme) ticks s=some t ∧ Halted (leafBatchProgram K scheme) t ∧
      t.pc=address K scheme 8 ∧ Cached L t ∧ t.indices 24100=start+batchCount L start ∧
      ticks≤batchClock K q R L start ∧
      (∀ col : Fin (batchCount L start),∀ k<L.outputCount,
        NLAFFTClientBatchedPolynomialJoinGeometry.outputValue (joinLayout (batchLayout L start (batchCount L start))) t.memory col.val k=
          NLAFFTClientBatchedPolynomialJoinGeometry.outputValue (joinLayout (batchLayout L start (batchCount L start))) s.memory col.val k+
            (sourceLeaf (batchLayout L start (batchCount L start)) s.memory col).coeff k) ∧
      (∀ z,z<L.buffer → t.memory z=s.memory z) ∧
      NLAFFTClientBatchedCoreTwoProductFrame.MemoryFrame K q R (batchLayout L start (batchCount L start)) s.memory t.memory ∧
      (∀ i, 24200 ≤ i → t.indices i=s.indices i) ∧ (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨a,ea,pa,ha,ma,ra,ia⟩:=preparation_execute K scheme L start s hpc hc hStart
  obtain ⟨b,eb,pb,hb,hInput,mb,rb,ib⟩:=input_execute K scheme L start a pa ha
  obtain ⟨tc,c,ec,pc,hc',clock,hu,mc,fc,ic,rc⟩:=core_execute K scheme hK hq L start v hs b pb hb hInput
  obtain ⟨t,et,pt,ht,hAdvance,mt,rt,it⟩:=advance_execute K scheme L start c pc hc'
  have he : execute (leafBatchProgram K scheme) (14+(16+(tc+2))) s=some t := by
    rw [execute_add,ea,Option.bind_some,execute_add,eb,Option.bind_some,execute_add,ec,Option.bind_some]
    exact et
  refine ⟨_,t,he,program_halted K scheme t pt,pt,ht,hAdvance,?_,?_,?_,?_,?_,?_⟩
  · dsimp only [batchClock]
    omega
  · simpa only [mt,mb,ma] using hu
  · intro z hz
    exact (congrFun mt z).trans ((mc z hz).trans ((congrFun mb z).trans (congrFun ma z)))
  · simpa only [mt,mb,ma] using fc
  · intro i hi
    exact (it i hi).trans ((ic i hi).trans ((ib i hi).trans (ia i hi)))
  · intro i hi
    exact (congrFun rt i).trans ((rc i hi).trans ((congrFun rb i).trans (congrFun ra i)))

end NLAFFTClientBatchedCoreLeafBatchExecution
