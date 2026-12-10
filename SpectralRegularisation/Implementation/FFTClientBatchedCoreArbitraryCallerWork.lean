module

/- Attributed source port of BatchedCoreArbitraryCallerWork; original pinned source SHA256 bf270844a068356d9aace7e1f962a9389223eee737c1d68e3f4e5c79bf3b1526. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreArbitraryExecutionWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreArbitraryCaller
open DeterministicSpectralRegularisation NLAFFTClientBatchedCoreTwoProductData
open NLAFFTClientBatchedCoreArbitraryExecution NLAFFTClientBatchedCoreArbitraryOrderData
open NLAFFTClientBatchedCoreArbitraryOrderSelection NLAFFTClientBatchedCoreArbitraryOrderIdentity
variable {q R : ℕ}

theorem arbitraryProgram_in_caller (before after : Program) (stop : Instruction)
    (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (hK : 32 ≤ K) (hq : 2 ≤ q)
    (L : Layout) (s : MachineState) (hp : s.pc=before.length) (hi : Inputs L s)
    (hU : L.weights+2*(L.alpha*L.weightCount) ≤ L.buffer)
    (hV : L.left+2*(L.alpha*L.halfPrecision) ≤ L.buffer)
    (hW : L.right+2*(L.beta*L.halfPrecision) ≤ L.buffer) :
    ∃ ticks t,execute (embedProgram before (arbitraryProgram K scheme) after stop) ticks s=some t ∧
      (embedProgram before (arbitraryProgram K scheme) after stop)[t.pc]?=some stop ∧
      ticks ≤ clock K q R L ∧ t.indices 15=finalBase L (precision L) ∧
      t.indices 16=finalBase L (precision L)+2*L.outputCount*L.beta ∧
      (∀ col : Fin L.beta,∀ k<L.outputCount,
        NLAPolynomialDegree.readComplex t.memory (t.indices 15) (col.val*L.outputCount+k)=
          (resultPolynomial L s.memory col).coeff k) ∧
      (∀ z,z<L.buffer → t.memory z=s.memory z) ∧
      (∀ i,28000 ≤ i → t.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let initial : MachineState:={s with pc:=0}
  have hi0 : Inputs L initial := NLAFFTClientBatchedCoreInputState.core_inputs_pc L s hi 0
  obtain ⟨ticks,u,eu,hu,cu,p15,p16,uu,mu,iu,ru⟩:=arbitraryProgram_correct K scheme hK hq
    L initial rfl hi0 hU hV hW
  have hStart : relocateState before.length initial=s := by
    cases s
    simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨ticks,relocateState before.length u,?_,?_,cu,p15,p16,uu,mu,iu,ru⟩
  · simpa only [hStart] using embedProgram_execute before (arbitraryProgram K scheme) after stop ticks initial u eu
  · exact embedProgram_halt_target before (arbitraryProgram K scheme) after stop u hu

end NLAFFTClientBatchedCoreArbitraryCaller
