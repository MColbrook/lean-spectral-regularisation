module

/- Attributed source port of CauchyDenseNodeProductStageWork; original pinned source SHA256 0c91bf0a8ea1589deffd7dc8cf2b3795c644b67140e93a0c0718787cb31c4453. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.CauchyDenseDomainWork
public import SpectralRegularisation.Implementation.FFTClientCauchyDenseArgumentsWork
public import SpectralRegularisation.Implementation.CauchyDenseStageExecutionWork
public import SpectralRegularisation.Implementation.FFTClientCauchyNodeProductCallerWork

@[expose] public section

noncomputable section
namespace NLAFFTClientCauchyDenseNodeProductStage
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLACauchyDenseLayout NLACauchyDenseSetup NLAFFTClientCauchyDenseArguments NLACauchyDenseStageExecution NLACauchyDenseDomain
open NLAFFTClientPolynomialCoefficientArrayView

def QProgram (K : ℕ) : Program := configuredProgram QArguments (NLAFFTClientCauchyNodeProductExecution.nodeProgram K)

theorem QProgram_correct (K n w r a b U V B output base : ℕ) (hK : 32 ≤ K)
 (s : MachineState) (hp : s.pc=0) (h : Cached n w r a b U V B output base s)
 (hs : SourcesBefore n w r a b U V B output base) :
 ∃ ticks t,execute (QProgram K) ticks s=some t ∧ Halted (QProgram K) t ∧
 Cached n w r a b U V B output base t ∧ ticks ≤ 5+NLAFFTClientCauchyNodeProductExecution.nodeClock K n ∧
 (∀ i,i<n+1 → NLAPolynomialDegree.readComplex t.memory (nodePolynomial n w r base) i=
  (NLAPolynomialProductTreeProduct.pointProduct n (NLAPolynomialDegree.readComplex s.memory b)).coeff i) ∧
 (NLAPolynomialProductTreeProduct.pointProduct n (NLAPolynomialDegree.readComplex s.memory b)).Monic ∧
 (NLAPolynomialProductTreeProduct.pointProduct n (NLAPolynomialDegree.readComplex s.memory b)).natDegree=n ∧
 (∀ x,(x<nodePolynomial n w r base ∨ nodePolynomial n w r base+2*(n+1) ≤ x) →
  (x<stageArena n w r base ∨ NLAFFTClientCauchyNodeProductExecution.scratchEnd K n (stageArena n w r base) ≤ x) → t.memory x=s.memory x) ∧
 (∀ i,51000 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
 let m:=run QArguments s
 have ham : QArguments∈argumentLists := by simp [argumentLists]
 have cm : Cached n w r a b U V B output base m:=arguments_cached QArguments ham n w r a b U V B output base s h
 obtain ⟨m0,m15,m16,m17⟩:=QArguments_values n w r a b U V B output base s h
 obtain ⟨hNodes,hOutput⟩:=Q_domain n w r a b U V B output base hs
 obtain ⟨ticks,t,he,hh,ht,_n,_o,_end,hrow,hMonic,hDegree,hm,hi,hr⟩:=
  NLAFFTClientCauchyNodeProductExecution.nodeProgram_correct K n b (nodePolynomial n w r base) (stageArena n w r base) hK
  (NLAPolynomialDegree.readComplex s.memory b) {m with pc:=0} rfl m0 m15 m16 m17 hNodes hOutput
  (by intro i hi;simpa only [m,run_memory])
 have ct : Cached n w r a b U V B output base t:=cached_transfer n w r a b U V B output base m t cm (fun i hi2=>hi i (by omega))
 let z:=relocateState (program QArguments).length t
 have cz : Cached n w r a b U V B output base z:=cached_transfer n w r a b U V B output base t z ct (fun _ _=>rfl)
 have heAll:=configured_execute QArguments (NLAFFTClientCauchyNodeProductExecution.nodeProgram K) s t hp ticks he
 have hhAll:=configured_halted QArguments (NLAFFTClientCauchyNodeProductExecution.nodeProgram K) t hh
 refine ⟨4+1+ticks,z,heAll,hhAll,cz,?_,?_,hMonic,hDegree,?_,?_,?_⟩
 · omega
 · intro i hi2
   have hc:=row_coefficient t.memory (nodePolynomial n w r base) (n+1) 0 i hi2
   rw [hrow] at hc
   simpa only [z,relocated_memory,Nat.zero_mul,Nat.zero_add] using hc.symm
 · intro x hx hx2
   simpa only [z,relocated_memory,m,run_memory] using hm x hx hx2
 · intro i hi2
   exact (hi i (by omega)).trans (arguments_high QArguments ham s i (by omega))
 · intro i hi2
   simpa only [z,relocated_reals,m,run_reals] using hr i hi2

end NLAFFTClientCauchyDenseNodeProductStage
end
