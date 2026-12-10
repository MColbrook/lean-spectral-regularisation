module

public import SpectralRegularisation.Implementation.SeedEigenvectorDirectProgramWork

@[expose] public section

/-! Ordinary word interpretation of the actually computed descending
Vandermonde matrix. The matrix is defined from initial node words. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedEigenvectorDirectMeaning
open DeterministicSpectralRegularisation NLASeedEigenvectorDirectProgram
  NLAComplexSelectionMemory NLAMatrixMemoryRefinement

def descendingMatrix (memory : ℕ → ℝ) (nodes n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j=>word memory nodes j.val^(n-1-i.val)

theorem matrix_prefix (n base frontier : ℕ) (initial final : ℕ → ℝ)
    (hspan : base+2*(n*n) ≤ frontier)
    (hmem : ∀ x,x < frontier → final x=initial x) :
    readMatrix final base n=readMatrix initial base n := by
  ext i j
  have hlt:=rowMajor_lt n i.val j.val i.is_lt j.is_lt
  change Complex.mk (final (base+2*(n*i.val+j.val))) (final (base+2*(n*i.val+j.val)+1))=
    Complex.mk (initial (base+2*(n*i.val+j.val))) (initial (base+2*(n*i.val+j.val)+1))
  rw [hmem _ (by omega),hmem _ (by omega)]

theorem vandermonde_meaning (initial saved final : MachineState)
    (hn : saved.indices 98000=initial.indices 0)
    (hnode : saved.indices 98001=initial.indices 91051)
    (hbase : saved.indices 98002=initial.indices 31)
    (hmem : saved.memory=initial.memory)
    (hv : NLASeedDescendingVandermonde.Result saved final) :
    readMatrix final.memory (initial.indices 31) (initial.indices 0)=
      descendingMatrix initial.memory (initial.indices 91051) (initial.indices 0) := by
  ext i j
  have hw:=hv.words i.val (by simpa [hn] using i.is_lt) j.val (by simpa [hn] using j.is_lt)
  rw [hn,hnode,hbase,hmem] at hw
  simpa only [readMatrix,descendingMatrix,word,NLAMatrixBlockGather.complexWord,Nat.mul_comm] using hw

theorem full_clock_bound (n : ℕ) :
    65*(n+1)^3+NLAOrdinaryRectangularProductProgram.clock n n+74 ≤ 200*(n+1)^3 := by
  unfold NLAOrdinaryRectangularProductProgram.clock
  ring_nf
  omega

end NLASeedEigenvectorDirectMeaning
end
