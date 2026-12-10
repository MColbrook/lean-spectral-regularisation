module

public import SpectralRegularisation.Implementation.RootSeedPrefixProgramWork
public import SpectralRegularisation.Implementation.RootSeedPrefixReductionAllocationWork

@[expose] public section

/-! Persistent actual target data needed after F, GS and the second jitter.
Only permanent words and metadata are retained. The temporary REAL190
from the first jitter is not presumed to survive the GS arithmetic. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedPrefixTargetData
open Polynomial Matrix DeterministicSpectralRegularisation NLAPolynomialDegree
  NLARootSeedKrylovWordBridge NLARootSeedRowUpdateMachine NLARootSeedTargetProductProgram
open scoped Matrix.Norms.L2Operator

structure Data (source current : MachineState) : Prop where
  dimension : current.indices 0=source.indices 0
  cachedDimension : current.indices 91000=source.indices 0
  level : current.indices 91010=NLARootSeedRealPrecisionExecution.countLevel source
  precision : current.indices 4500=NLARootSeedRootJitterProgram.precisionBits source
  savedDelta : current.registers 90000=source.registers 89
  metadata : ∀ i,15 ≤ i → i ≤ 30 → current.indices i=source.indices i
  coefficient_data : CoefficientData current
  h_end : current.indices 34+2*(current.indices 0*current.indices 0) ≤ current.indices 31
  f_end : current.indices 91050+2*(current.indices 0+1) ≤ current.indices 31
  nodes_end : current.indices 91051+2*source.indices 0 ≤ current.indices 31
  frontier : source.indices 31 ≤ current.indices 31
  memory_prefix : ∀ a,a < source.indices 31 → current.memory a=source.memory a
  monic : (targetPolynomial current).Monic
  degree : (targetPolynomial current).natDegree=current.indices 0
  coefficients : ∀ j,j ≤ current.indices 0 →
    readComplex current.memory (current.indices 91050) j=(targetPolynomial current).coeff j
  node_norm : ∀ j : Fin (source.indices 0),‖readComplex current.memory (current.indices 91051) j‖ ≤ 3
  node_strictMono : StrictMono (fun j : Fin (source.indices 0)=>(readComplex current.memory (current.indices 91051) j).re)
  node_injective : Function.Injective (fun j : Fin (source.indices 0)=>readComplex current.memory (current.indices 91051) j)
  assigned : matrixWords (current.indices 0) (current.indices 34) current.memory=
    NLARootSeedPoleAssignment.assignedRowMatrix (matrixWords (current.indices 0) (current.indices 16) current.memory)
      (lt_of_lt_of_le (by decide : 0 < 2) coefficient_data.dimension)
      (NLARootSeedRowInterpolation.correctionRow (matrixWords (current.indices 0) (current.indices 16) current.memory)
        (targetPolynomial current))
  row_error : ‖matrixWords (source.indices 0) (current.indices 34) current.memory-
    matrixWords (source.indices 0) (source.indices 16) source.memory‖ ≤ source.registers 89/512

theorem of_target_row {source current : MachineState} (h : NLARootSeedTargetRowMeaning.Result source current) :
    Data source current := by
  refine ⟨h.target.dimension,h.target.cachedDimension,h.target.level,h.target.precision,h.target.savedDelta,
    h.target.metadata,h.target.coefficient_data,h.h_end,h.f_end,h.target.nodes_end,h.target.frontier_mono,
    h.target.memory_prefix,h.target.monic,?_,?_,h.target.node_norm,h.target.node_strictMono,h.target.node_injective,
    h.assigned,h.row_error⟩
  · exact h.target.degree.trans h.target.dimension.symm
  · intro j hj
    exact h.target.coefficients j (by rw [h.target.dimension] at hj;exact hj)

def StableIndex (i : ℕ) : Prop := i=0 ∨ i=34 ∨ i=4500 ∨ (15 ≤ i ∧ i ≤ 30) ∨
  i=91000 ∨ i=91010 ∨ i=91050 ∨ i=91051

structure Frame (initial final : MachineState) : Prop where
  indices : ∀ i,StableIndex i → final.indices i=initial.indices i
  delta : final.registers 90000=initial.registers 90000
  memory_prefix : ∀ a,a < initial.indices 31 → final.memory a=initial.memory a
  frontier : initial.indices 31 ≤ final.indices 31

theorem word_prefix (n base frontier : ℕ) (before after : ℕ → ℝ)
    (hSpan : base+2*n ≤ frontier) (hm : ∀ a,a < frontier → after a=before a) (j : ℕ) (hj : j<n) :
    readComplex after base j=readComplex before base j := by
  simp only [readComplex,hm _ (by omega : base+2*j < frontier),hm _ (by omega : base+2*j+1 < frontier)]

theorem target_polynomial_fin (s : MachineState) : targetPolynomial s=
    ∏ j : Fin (s.indices 0),(X-C (readComplex s.memory (s.indices 91051) j)) := by
  unfold targetPolynomial NLAPolynomialProductTreeProduct.pointProduct
  symm
  exact Fin.prod_univ_eq_prod_range (fun j => X-C (readComplex s.memory (s.indices 91051) j)) (s.indices 0)

theorem target_poly_transfer {initial final : MachineState} (h : Frame initial final)
    (hNodes : initial.indices 91051+2*initial.indices 0 ≤ initial.indices 31) :
    targetPolynomial final=targetPolynomial initial := by
  unfold targetPolynomial NLAPolynomialProductTreeProduct.pointProduct
  rw [h.indices 0 (by unfold StableIndex;omega),h.indices 91051 (by unfold StableIndex;omega)]
  apply Finset.prod_congr rfl
  intro j hj
  change X-C (readComplex final.memory (initial.indices 91051) j)=
    X-C (readComplex initial.memory (initial.indices 91051) j)
  rw [word_prefix _ _ _ initial.memory final.memory hNodes h.memory_prefix j (Finset.mem_range.mp hj)]

end NLARootSeedPrefixTargetData
end
