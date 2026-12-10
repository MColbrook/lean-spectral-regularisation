module

/- Original coefficient input to computed padded polynomial and reciprocal.
   All capacity, saved metadata, allocator arguments and traces are derived. -/
public import SpectralRegularisation.Implementation.PolynomialLogStateWork

@[expose] public section

noncomputable section
namespace NLAPolynomialLogReciprocalPrefix
open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial NLANewtonReciprocal
open NLAPolynomialLogProgram NLAPolynomialLogSetup NLAPolynomialLogCalls NLAPolynomialLogState

theorem prefix_execution (k M N source output B : ℕ) (hk : 2≤k)
    (hBefore : source+2*M≤B) (f : Polynomial ℂ) (hf : f.degree<(M:WithBot ℕ)) (hf0 : f.coeff 0=1)
    (s : MachineState) (hpc : s.pc=0) (hM : s.indices 0=M) (hN : s.indices 1=N)
    (hSource : s.indices 15=source) (hOutput : s.indices 16=output) (hB : s.indices 17=B)
    (hWords : ∀ i<M, readComplex s.memory source i=f.coeff i) :
    let P := NLATruncatedReciprocalMachine.workCapacity M N
    let K := Nat.clog 2 (max M N)
    ∃ ticks final, execute (rootProgram k) ticks s=some final ∧ final.pc=address k 2 ∧
      ticks ≤ K*(2*NLAToomRootExecution.rootClock k P+48*P+102)+38*P+3*K+137 ∧
      InputData M N source output B final ∧ final.indices 1024=P ∧
      M≤P ∧ N≤P ∧ 0<P ∧ P<2*max 1 (max M N) ∧
      (∀ i<P, readComplex final.memory B i=f.coeff i) ∧
      (∀ i<P, readComplex final.memory (B+2*P) i=(inverseApprox f K).coeff i) ∧
      (∀ z, z<B ∨ B+10*P+NLAToomRootExecution.scratchWords k P≤z → final.memory z=s.memory z) ∧
      (∀ r, 4530≤r → final.indices r=s.indices r) ∧ (∀ r, 32≤r → final.registers r=s.registers r) := by
  let cached := prepared k 0 1 cacheAssignments s
  have heCache : execute (rootProgram k) 11 s=some cached :=
    setup_execution k 0 1 cacheAssignments (by decide) rfl s (by simpa [address,blockLengths] using hpc)
  obtain ⟨hCM,hCN,hCS,hCO,hCB,hMArg,hNArg,hSourceArg,hBArg⟩ := cache_values {s with pc := 0}
  have hCachedMemory : cached.memory=s.memory := setup_memory k 0 1 cacheAssignments s
  have hCachedData : InputData M N source output B cached := {
    sourceCount := hCM.trans hM
    targetCount := hCN.trans hN
    sourcePointer := hCS.trans hSource
    outputPointer := hCO.trans hOutput
    workspace := hCB.trans hB }
  obtain ⟨ticks,final,he,hp,ht,hK,hP,hBase,hMP,hNP,hPositive,hUpper,hF,hInverse,hm,hi,hr⟩ :=
    reciprocal_execution k M N source B hk hBefore f hf (by simp [hf0]) cached rfl
      (hMArg.trans hM) (hNArg.trans hN) (hSourceArg.trans hSource) (hBArg.trans hB)
      (by simpa only [hCachedMemory] using hWords)
  refine ⟨11+ticks,final,?_,hp,by omega,?_,hP,hMP,hNP,hPositive,hUpper,hF,hInverse,?_,?_,?_⟩
  · rw [execute_add,heCache,Option.bind_some]
    exact he
  · exact InputData.transfer M N source output B cached final hCachedData (by intro r hLo hHi;exact hi r (by omega))
  · intro z hz
    exact (hm z hz).trans (congrFun hCachedMemory z)
  · intro r hLo
    exact (hi r (by omega)).trans (setup_high_frame k 0 1 cacheAssignments s (Or.inl rfl) r hLo)
  · intro r hLo
    exact (hr r hLo).trans (congrFun (setup_registers k 0 1 cacheAssignments s) r)

end NLAPolynomialLogReciprocalPrefix
