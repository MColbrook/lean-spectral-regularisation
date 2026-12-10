module

/- Attributed source port of CauchyDensePolynomialStagesWork; original pinned source SHA256 6385edb1436d41e06209aeac937f7327d6e3063609b8dd263cf5cbb3dbb3cbac. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.CauchyDenseDomainWork
public import SpectralRegularisation.Implementation.CauchyDenseStageExecutionWork
public import SpectralRegularisation.Implementation.FFTClientCauchyDenseArgumentsWork
public import SpectralRegularisation.Implementation.FFTClientBatchedNodeInterpolationCallerWork
public import SpectralRegularisation.Implementation.FFTClientBatchedNodeWeightedCallerWork

@[expose] public section

noncomputable section
namespace NLAFFTClientCauchyDensePolynomialStages
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLACauchyDenseLayout NLACauchyDenseSetup NLAFFTClientCauchyDenseArguments NLACauchyDenseStageExecution NLACauchyDenseDomain
open NLAFFTClientPolynomialCoefficientArrayView

def leftProgram (K : ℕ) : Program := configuredProgram leftArguments (NLAFFTClientBatchedNodeInterpolationProgram.batchProgram K)

theorem leftProgram_correct (K n w r a b U V B output base : ℕ) (hK : 32 ≤ K)
 (s : MachineState) (hp : s.pc=0)
 (h : Cached n w r a b U V B output base s)
 (hs : SourcesBefore n w r a b U V B output base)
 (hDistinct : Set.InjOn (NLAPolynomialDegree.readComplex s.memory a) (↑(Finset.range n)))
 : ∃ ticks t,execute (leftProgram K) ticks s=some t ∧ Halted (leftProgram K) t ∧
 Cached n w r a b U V B output base t ∧
 ticks ≤ 7+NLAFFTClientBatchedNodeInterpolationLoop.batchClock K w n ∧
 (∀ l,l<w → rowPolynomial t.memory (leftPolynomial n w r base) n l=
  NLAFFTClientBatchedNodeInterpolationInvariant.rowInterpolant n (uTranspose n w r base) l (NLAPolynomialDegree.readComplex s.memory a) s.memory) ∧
 (∀ x,(x<leftPolynomial n w r base ∨ leftPolynomial n w r base+w*(2*n) ≤ x) →
 (x<stageArena n w r base ∨ NLAFFTClientPolynomialInterpolationLayout.endAddress K n (stageArena n w r base) ≤ x) → t.memory x=s.memory x) ∧
 (∀ i,51000 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
 let m:=run leftArguments s
 have ham : leftArguments∈argumentLists := by simp [argumentLists]
 have cm : Cached n w r a b U V B output base m:=arguments_cached leftArguments ham n w r a b U V B output base s h
 obtain ⟨m0,m1,m15,m16,m17,m18⟩:=leftArguments_values n w r a b U V B output base s h
 obtain ⟨hNodes,hValues,hOutput⟩:=left_domain n w r a b U V B output base hs
 obtain ⟨ticks,t,he,hh,_pc,ht,_r,_n,_o,_end,hw,hm,hi,hr⟩:=
  NLAFFTClientBatchedNodeInterpolationLoop.batchProgram_correct K w n a (uTranspose n w r base) (leftPolynomial n w r base) (stageArena n w r base) hK
  (NLAPolynomialDegree.readComplex s.memory a) hDistinct {m with pc:=0} rfl m0 m1 m15 m16 m17 m18 hNodes hValues hOutput
  (by intro i hi;simpa only [m,run_memory])
 have ct : Cached n w r a b U V B output base t:=cached_transfer n w r a b U V B output base m t cm (fun i hi2=>hi i (by omega))
 let z:=relocateState (program leftArguments).length t
 have cz : Cached n w r a b U V B output base z:=cached_transfer n w r a b U V B output base t z ct (fun _ _=>rfl)
 have heAll:=configured_execute leftArguments (NLAFFTClientBatchedNodeInterpolationProgram.batchProgram K) s t hp ticks he
 have hhAll:=configured_halted leftArguments (NLAFFTClientBatchedNodeInterpolationProgram.batchProgram K) t hh
 refine ⟨6+1+ticks,z,heAll,hhAll,cz,?_,?_,?_,?_,?_⟩
 · omega
 · intro l hl
   simpa only [z,relocated_memory,m,run_memory] using hw l hl
 · intro x hx hx2
   simpa only [z,relocated_memory,m,run_memory] using hm x hx hx2
 · intro i hi2
   exact (hi i (by omega)).trans (arguments_high leftArguments ham s i (by omega))
 · intro i hi2
   simpa only [z,relocated_reals,m,run_reals] using hr i hi2

def rightProgram (K : ℕ) : Program := configuredProgram rightArguments (NLAFFTClientBatchedNodeWeightedProgram.batchProgram K)

theorem rightProgram_correct (K n w r a b U V B output base : ℕ) (hK : 32 ≤ K)
 (s : MachineState) (hp : s.pc=0)
 (h : Cached n w r a b U V B output base s)
 (hs : SourcesBefore n w r a b U V B output base)
 : ∃ ticks t,execute (rightProgram K) ticks s=some t ∧ Halted (rightProgram K) t ∧
 Cached n w r a b U V B output base t ∧
 ticks ≤ 7+NLAFFTClientBatchedNodeWeightedLoop.batchClock K w n ∧
 (∀ l,l<w → rowPolynomial t.memory (rightPolynomial n w r base) n l=
  NLAFFTClientBatchedNodeWeightedInvariant.rowInterpolant n (V) l (NLAPolynomialDegree.readComplex s.memory b) s.memory) ∧
 (∀ x,(x<rightPolynomial n w r base ∨ rightPolynomial n w r base+w*(2*n) ≤ x) →
 (x<stageArena n w r base ∨ NLAFFTClientBatchedNodeWeightedExecution.scratchEnd K n (stageArena n w r base) ≤ x) → t.memory x=s.memory x) ∧
 (∀ i,51000 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
 let m:=run rightArguments s
 have ham : rightArguments∈argumentLists := by simp [argumentLists]
 have cm : Cached n w r a b U V B output base m:=arguments_cached rightArguments ham n w r a b U V B output base s h
 obtain ⟨m0,m1,m15,m16,m17,m18⟩:=rightArguments_values n w r a b U V B output base s h
 obtain ⟨hNodes,hValues,hOutput⟩:=right_domain n w r a b U V B output base hs
 obtain ⟨ticks,t,he,hh,_pc,ht,_r,_n,_o,_end,hw,hm,hi,hr⟩:=
  NLAFFTClientBatchedNodeWeightedLoop.batchProgram_correct K w n b (V) (rightPolynomial n w r base) (stageArena n w r base) hK
  (NLAPolynomialDegree.readComplex s.memory b)  {m with pc:=0} rfl m0 m1 m15 m16 m17 m18 hNodes hValues hOutput
  (by intro i hi;simpa only [m,run_memory])
 have ct : Cached n w r a b U V B output base t:=cached_transfer n w r a b U V B output base m t cm (fun i hi2=>hi i (by omega))
 let z:=relocateState (program rightArguments).length t
 have cz : Cached n w r a b U V B output base z:=cached_transfer n w r a b U V B output base t z ct (fun _ _=>rfl)
 have heAll:=configured_execute rightArguments (NLAFFTClientBatchedNodeWeightedProgram.batchProgram K) s t hp ticks he
 have hhAll:=configured_halted rightArguments (NLAFFTClientBatchedNodeWeightedProgram.batchProgram K) t hh
 refine ⟨6+1+ticks,z,heAll,hhAll,cz,?_,?_,?_,?_,?_⟩
 · omega
 · intro l hl
   simpa only [z,relocated_memory,m,run_memory] using hw l hl
 · intro x hx hx2
   simpa only [z,relocated_memory,m,run_memory] using hm x hx hx2
 · intro i hi2
   exact (hi i (by omega)).trans (arguments_high rightArguments ham s i (by omega))
 · intro i hi2
   simpa only [z,relocated_reals,m,run_reals] using hr i hi2

def rhsProgram (K : ℕ) : Program := configuredProgram rhsArguments (NLAFFTClientBatchedNodeInterpolationProgram.batchProgram K)

theorem rhsProgram_correct (K n w r a b U V B output base : ℕ) (hK : 32 ≤ K)
 (s : MachineState) (hp : s.pc=0)
 (h : Cached n w r a b U V B output base s)
 (hs : SourcesBefore n w r a b U V B output base)
 (hDistinct : Set.InjOn (NLAPolynomialDegree.readComplex s.memory b) (↑(Finset.range n)))
 : ∃ ticks t,execute (rhsProgram K) ticks s=some t ∧ Halted (rhsProgram K) t ∧
 Cached n w r a b U V B output base t ∧
 ticks ≤ 7+NLAFFTClientBatchedNodeInterpolationLoop.batchClock K r n ∧
 (∀ l,l<r → rowPolynomial t.memory (rhsPolynomial n w r base) n l=
  NLAFFTClientBatchedNodeInterpolationInvariant.rowInterpolant n (bTranspose n w r base) l (NLAPolynomialDegree.readComplex s.memory b) s.memory) ∧
 (∀ x,(x<rhsPolynomial n w r base ∨ rhsPolynomial n w r base+r*(2*n) ≤ x) →
 (x<stageArena n w r base ∨ NLAFFTClientPolynomialInterpolationLayout.endAddress K n (stageArena n w r base) ≤ x) → t.memory x=s.memory x) ∧
 (∀ i,51000 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
 let m:=run rhsArguments s
 have ham : rhsArguments∈argumentLists := by simp [argumentLists]
 have cm : Cached n w r a b U V B output base m:=arguments_cached rhsArguments ham n w r a b U V B output base s h
 obtain ⟨m0,m1,m15,m16,m17,m18⟩:=rhsArguments_values n w r a b U V B output base s h
 obtain ⟨hNodes,hValues,hOutput⟩:=rhs_domain n w r a b U V B output base hs
 obtain ⟨ticks,t,he,hh,_pc,ht,_r,_n,_o,_end,hw,hm,hi,hr⟩:=
  NLAFFTClientBatchedNodeInterpolationLoop.batchProgram_correct K r n b (bTranspose n w r base) (rhsPolynomial n w r base) (stageArena n w r base) hK
  (NLAPolynomialDegree.readComplex s.memory b) hDistinct {m with pc:=0} rfl m0 m1 m15 m16 m17 m18 hNodes hValues hOutput
  (by intro i hi;simpa only [m,run_memory])
 have ct : Cached n w r a b U V B output base t:=cached_transfer n w r a b U V B output base m t cm (fun i hi2=>hi i (by omega))
 let z:=relocateState (program rhsArguments).length t
 have cz : Cached n w r a b U V B output base z:=cached_transfer n w r a b U V B output base t z ct (fun _ _=>rfl)
 have heAll:=configured_execute rhsArguments (NLAFFTClientBatchedNodeInterpolationProgram.batchProgram K) s t hp ticks he
 have hhAll:=configured_halted rhsArguments (NLAFFTClientBatchedNodeInterpolationProgram.batchProgram K) t hh
 refine ⟨6+1+ticks,z,heAll,hhAll,cz,?_,?_,?_,?_,?_⟩
 · omega
 · intro l hl
   simpa only [z,relocated_memory,m,run_memory] using hw l hl
 · intro x hx hx2
   simpa only [z,relocated_memory,m,run_memory] using hm x hx hx2
 · intro i hi2
   exact (hi i (by omega)).trans (arguments_high rhsArguments ham s i (by omega))
 · intro i hi2
   simpa only [z,relocated_reals,m,run_reals] using hr i hi2

end NLAFFTClientCauchyDensePolynomialStages
end
