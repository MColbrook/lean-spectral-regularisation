module

public import SpectralRegularisation.Implementation.BalancedRecoveryLaurentAccuracyWork
public import SpectralRegularisation.Implementation.BalancedRecoveryFactorFromRowCallerWork
public import SpectralRegularisation.Implementation.BalancedRecoveryBackCallerWork
public import SpectralRegularisation.Implementation.BalancedRecoveryFactorAccuracyWork

@[expose] public section

/-! One fixed S-to-original-inner-factor program. Polynomial rowModel is a
ghost interpretation of an already executed ordinary row, never a code input. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryCircleProgram
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLABalancedRecoveryStageSequence
open scoped BigOperators

def rowModel (m : ℕ) (memory : ℕ→ℝ) (base : ℕ) : ℂ[X] :=
  ∑ j∈Finset.range m,monomial j (readComplex memory base j)

def circleProgram (radix power : ℕ) : Program :=
  sequenceProgram (NLABalancedRecoveryLaurentProgram.laurentProgram radix power)
    (sequenceProgram (NLABalancedRecoveryFactorFromRow.rootProgram radix)
      (NLABalancedRecoveryBackProgram.backProgram radix))

def privateIndices : List ℕ := NLABalancedRecoveryDepthCalls.indexScratch++
  NLADyadicRecoveryPowerExecution.indexScratch++[32013,32004,32005,32006]++
  [32007,32008,32013,32014,32015,32016,32017]++
  [32013,32014,32015,32020,32021,32022,32023,32024,32025,32026,32027]++
  NLABalancedRecoveryBackProgram.privateIndices

def innerModel (k : ℕ) (c : ℂ) (r : ℝ) (row : ℂ[X]) : ℂ[X] :=
  NLABalancedRecoveryBackProgram.backPolynomial k c r
    (NLABalancedRecoveryFiniteExpError.factorFromTail k row.divX)

theorem private_frame_parts (i : ℕ) (hnot : i∉privateIndices) :
    i∉NLABalancedRecoveryDepthCalls.indexScratch ∧
      i∉NLADyadicRecoveryPowerExecution.indexScratch ∧ i∉[32013,32004,32005,32006] ∧
      i∉[32007,32008,32013,32014,32015,32016,32017] ∧
      i∉[32013,32014,32015,32020,32021,32022,32023,32024,32025,32026,32027] ∧
      i∉NLABalancedRecoveryBackProgram.privateIndices := by
  simp only [privateIndices,List.mem_append,not_or] at hnot
  tauto

theorem rowModel_coeff (m base i : ℕ) (memory : ℕ→ℝ) (hi : i<m) :
    (rowModel m memory base).coeff i=readComplex memory base i := by
  classical
  simp [rowModel,coeff_monomial,hi]

theorem rowModel_tail_coeff (m base i : ℕ) (memory : ℕ→ℝ) (hi : i+1<m) :
    (rowModel m memory base).divX.coeff i=readComplex memory base (i+1) := by
  rw [coeff_divX,rowModel_coeff m base (i+1) memory hi]

theorem laurent_output_separate (radix m k A : ℕ) (hk : k<m) :
    NLABalancedRecoveryInverseCropProgram.compactBase radix m (4*m+2) A+2*(k+1) ≤
      NLABrentKungRawLaurentRowProgram.workspaceEnd radix m
        (NLABalancedRecoveryInverseCropProgram.workspaceEnd radix m (4*m+2) A) := by
  have h:=NLABalancedRecoveryLaurentExecution.raw_workspace_base_le radix m
    (NLABalancedRecoveryInverseCropProgram.workspaceEnd radix m (4*m+2) A)
  unfold NLABalancedRecoveryInverseCropProgram.workspaceEnd at h ⊢
  omega

end NLABalancedRecoveryCircleProgram
end
