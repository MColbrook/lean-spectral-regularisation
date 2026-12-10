module

public import SpectralRegularisation.Implementation.BatchedCoreArbitraryRuntimeWork

@[expose] public section

noncomputable section
namespace NLABatchedCoreArbitraryUniformExecution
open DeterministicSpectralRegularisation NLABatchedCoreTwoProductData
open NLABatchedCoreArbitraryExecution NLABatchedCoreArbitraryCaller
open NLABatchedCoreArbitraryOrderData NLABatchedCoreArbitraryOrderSelection
open NLABatchedCoreArbitraryOrderIdentity NLABatchedCoreArbitraryClockEnvelope NLABatchedCoreArbitraryRuntime

/- ONE checked rational scheme, fixed Toom16 code and constant precede every
runtime order, width, RHS count, ordinary-word input and arbitrary caller.
All intermediate arrays, dyadic size, zeroing and crop are actually derived. -/
theorem exists_uniform_caller :
    ∃ q R : ℕ,∃ scheme : NLAFixedRankMatrix.Scheme q R,∃ C : ℝ,2 ≤ q ∧ 0<C ∧
      ∀ (before after : Program) (stop : Instruction) (L : Layout),
      0<L.halfPrecision → L.alpha ≤ 16*L.halfPrecision → L.weightCount ≤ L.halfPrecision →
      L.outputCount ≤ 16*L.halfPrecision →
      ∀ s : MachineState,s.pc=before.length → Inputs L s →
      L.weights+2*(L.alpha*L.weightCount) ≤ L.buffer →
      L.left+2*(L.alpha*L.halfPrecision) ≤ L.buffer →
      L.right+2*(L.beta*L.halfPrecision) ≤ L.buffer →
      ∃ ticks t,execute (embedProgram before (arbitraryProgram (2^16) scheme) after stop) ticks s=some t ∧
        (embedProgram before (arbitraryProgram (2^16) scheme) after stop)[t.pc]?=some stop ∧
        (ticks:ℝ) ≤ C*sourceEnvelope L ∧ t.indices 15=finalBase L (precision L) ∧
        t.indices 16=finalBase L (precision L)+2*L.outputCount*L.beta ∧
        (∀ col : Fin L.beta,∀ k<L.outputCount,
          NLAPolynomialDegree.readComplex t.memory (t.indices 15) (col.val*L.outputCount+k)=
            (resultPolynomial L s.memory col).coeff k) ∧
        (∀ z,z<L.buffer → t.memory z=s.memory z) ∧
        (∀ i,28000 ≤ i → t.indices i=s.indices i) ∧
        (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨q,R,scheme,C,hq,hC,hClock⟩:=exists_uniform_clock
  refine ⟨q,R,scheme,C,hq,hC,?_⟩
  intro before after stop L hn ha hm hp s hs hi hU hV hW
  obtain ⟨ticks,t,et,ht,ct,h15,h16,ut,mt,it,rt⟩:=arbitraryProgram_in_caller before after stop
    (2^16) scheme (by decide) hq L s hs hi hU hV hW
  have hReal : (ticks:ℝ) ≤ clock (2^16) q R L := (Nat.cast_le (α := ℝ)).mpr ct
  exact ⟨ticks,t,et,ht,hReal.trans (hClock L hn ha hm hp),h15,h16,ut,mt,it,rt⟩

end NLABatchedCoreArbitraryUniformExecution
