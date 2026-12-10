module

/- Attributed source port of CauchyDenseValueStagesWork; original pinned source SHA256 13d0a2385be695eb37c93afecf7d0a7c117cd43a7e87c59dd94b843aed12104b. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.CauchyDenseDomainWork
public import SpectralRegularisation.Implementation.FFTClientCauchyDenseArgumentsWork
public import SpectralRegularisation.Implementation.CauchyDenseStageExecutionWork
public import SpectralRegularisation.Implementation.FFTClientBatchedNodeEvaluationBatchCallerWork

@[expose] public section

noncomputable section
namespace NLAFFTClientCauchyDenseValueStages
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLACauchyDenseLayout NLACauchyDenseSetup NLAFFTClientCauchyDenseArguments NLACauchyDenseStageExecution NLACauchyDenseDomain
open NLAFFTClientPolynomialCoefficientArrayView

def evaluationProgram (K : ℕ) : Program := configuredProgram evaluationArguments (NLAFFTClientBatchedNodeEvaluationBatchProgram.batchProgram K)

theorem evaluationProgram_correct (K n w r a b U V B output base S : ℕ) (hK : 32 ≤ K)
 (s : MachineState) (hp : s.pc=0) (h : Cached n w r a b U V B output base s)
 (hs : SourcesBefore n w r a b U V B output base)
 (hSaved : s.indices 50031=S) (hCount : S ≤ 2*n)
 : ∃ ticks t,execute (evaluationProgram K) ticks s=some t ∧ Halted (evaluationProgram K) t ∧
 Cached n w r a b U V B output base t ∧ ticks ≤ 8+NLAFFTClientBatchedNodeEvaluationBatchLoop.batchClock K r S n ∧
 (∀ row,row<r → ∀ i,i<n → NLAPolynomialDegree.readComplex t.memory (remainderValues n w r base) (row*n+i)=
 (rowPolynomial s.memory (remainderCoefficients n w r base) S row).eval (NLAPolynomialDegree.readComplex s.memory a i)) ∧
 (∀ x,(x<remainderValues n w r base ∨ remainderValues n w r base+r*(2*n) ≤ x) →
 (x<stageArena n w r base ∨ NLAFFTClientBatchedNodeEvaluationExecution.scratchEnd K S n (stageArena n w r base) ≤ x) → t.memory x=s.memory x) ∧
 (∀ i,51000 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
 let m:=run evaluationArguments s
 have ham : evaluationArguments∈argumentLists := by simp [argumentLists]
 have cm : Cached n w r a b U V B output base m:=arguments_cached evaluationArguments ham n w r a b U V B output base s h
 obtain ⟨m0,m1,m2,m15,m16,m17,m18⟩:=evaluationArguments_values n w r a b U V B output base S s h hSaved
 obtain ⟨hValues,hNodes,hOutput⟩:=evaluation_domain n w r a b U V B output base S hs hCount
 obtain ⟨ticks,t,he,hh,_pc,ht,_r,_c,_n,_o,_end,hw,hm,hi,hr⟩:=
  NLAFFTClientBatchedNodeEvaluationBatchLoop.batchProgram_correct K r S n (remainderCoefficients n w r base) a (remainderValues n w r base) (stageArena n w r base) hK
  (NLAPolynomialDegree.readComplex s.memory a) {m with pc:=0} rfl m0 m1 m2 m15 m16 m17 m18 hValues hNodes hOutput
  (by intro i hi;simpa only [m,run_memory])
 have ct : Cached n w r a b U V B output base t:=cached_transfer n w r a b U V B output base m t cm (fun i hi2=>hi i (by omega))
 let z:=relocateState (program evaluationArguments).length t
 have cz : Cached n w r a b U V B output base z:=cached_transfer n w r a b U V B output base t z ct (fun _ _=>rfl)
 have heAll:=configured_execute evaluationArguments (NLAFFTClientBatchedNodeEvaluationBatchProgram.batchProgram K) s t hp ticks he
 have hhAll:=configured_halted evaluationArguments (NLAFFTClientBatchedNodeEvaluationBatchProgram.batchProgram K) t hh
 refine ⟨7+1+ticks,z,heAll,hhAll,cz,?_,?_,?_,?_,?_⟩
 · omega
 · intro row hrow i hi2
   simpa only [z,relocated_memory,m,run_memory] using hw row hrow i hi2
 · intro x hx hx2
   simpa only [z,relocated_memory,m,run_memory] using hm x hx hx2
 · intro i hi2
   exact (hi i (by omega)).trans (arguments_high evaluationArguments ham s i (by omega))
 · intro i hi2
   simpa only [z,relocated_reals,m,run_reals] using hr i hi2

def denominatorProgram (K : ℕ) : Program := configuredProgram denominatorArguments (NLAFFTClientBatchedNodeEvaluationExecution.rowProgram K)

theorem denominatorProgram_correct (K n w r a b U V B output base : ℕ) (hK : 32 ≤ K)
 (s : MachineState) (hp : s.pc=0) (h : Cached n w r a b U V B output base s)
 (hs : SourcesBefore n w r a b U V B output base)
 : ∃ ticks t,execute (denominatorProgram K) ticks s=some t ∧ Halted (denominatorProgram K) t ∧
 Cached n w r a b U V B output base t ∧ ticks ≤ 7+NLAFFTClientBatchedNodeEvaluationExecution.rowClock K (n+1) n ∧
 (∀ i,i<n → NLAPolynomialDegree.readComplex t.memory (denominatorValues n w r base) i=
 (rowPolynomial s.memory (nodePolynomial n w r base) (n+1) 0).eval (NLAPolynomialDegree.readComplex s.memory a i)) ∧
 (∀ x,(x<denominatorValues n w r base ∨ denominatorValues n w r base+2*n ≤ x) →
 (x<stageArena n w r base ∨ NLAFFTClientBatchedNodeEvaluationExecution.scratchEnd K (n+1) n (stageArena n w r base) ≤ x) → t.memory x=s.memory x) ∧
 (∀ i,51000 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
 let m:=run denominatorArguments s
 have ham : denominatorArguments∈argumentLists := by simp [argumentLists]
 have cm : Cached n w r a b U V B output base m:=arguments_cached denominatorArguments ham n w r a b U V B output base s h
 obtain ⟨m0,m1,m15,m16,m17,m18⟩:=denominatorArguments_values n w r a b U V B output base s h
 obtain ⟨hValues,hNodes,hOutput⟩:=denominator_domain n w r a b U V B output base hs
 obtain ⟨ticks,t,he,hh,ht,_n,_o,_end,hw,hm,hi,hr⟩:=
  NLAFFTClientBatchedNodeEvaluationExecution.rowProgram_correct K (n+1) n (nodePolynomial n w r base) a (denominatorValues n w r base) (stageArena n w r base) hK
  (NLAPolynomialDegree.readComplex s.memory a) {m with pc:=0} rfl m0 m1 m15 m16 m17 m18 hValues hNodes hOutput
  (by intro i hi;simpa only [m,run_memory])
 have ct : Cached n w r a b U V B output base t:=cached_transfer n w r a b U V B output base m t cm (fun i hi2=>hi i (by omega))
 let z:=relocateState (program denominatorArguments).length t
 have cz : Cached n w r a b U V B output base z:=cached_transfer n w r a b U V B output base t z ct (fun _ _=>rfl)
 have heAll:=configured_execute denominatorArguments (NLAFFTClientBatchedNodeEvaluationExecution.rowProgram K) s t hp ticks he
 have hhAll:=configured_halted denominatorArguments (NLAFFTClientBatchedNodeEvaluationExecution.rowProgram K) t hh
 refine ⟨6+1+ticks,z,heAll,hhAll,cz,?_,?_,?_,?_,?_⟩
 · omega
 · intro i hi2
   simpa only [z,relocated_memory,m,run_memory] using hw i hi2
 · intro x hx hx2
   simpa only [z,relocated_memory,m,run_memory] using hm x hx hx2
 · intro i hi2
   exact (hi i (by omega)).trans (arguments_high denominatorArguments ham s i (by omega))
 · intro i hi2
   simpa only [z,relocated_reals,m,run_reals] using hr i hi2

end NLAFFTClientCauchyDenseValueStages
end
