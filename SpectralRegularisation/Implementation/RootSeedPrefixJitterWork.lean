module

public import SpectralRegularisation.Implementation.RootSeedPrefixJitterDimensionsWork

@[expose] public section

/-! Execute the allocated second jitter from the actual triangular table.
The real order, positive divisors and final gap follow from the actual
computed target and unchanged original tolerance. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedPrefixJitter
open DeterministicSpectralRegularisation Matrix NLAPolynomialDegree NLAMatrixMemoryRefinement
  NLARootSeedPrefixTargetData NLARootSeedTriangularCertificate
  NLARootSeedPrefixJitterDimensions
open scoped Matrix.Norms.L2Operator BigOperators

def shifted (n : ℕ) (s : MachineState) : CMatrix n := readMatrix s.memory (s.indices 91080) n
def values (n : ℕ) (s : MachineState) : Fin n → ℂ := fun j => readComplex s.memory (s.indices 91081) j

structure Result (q R : ℕ) (initial coefficient final : MachineState) : Prop
    extends toUWT : NLARootSeedPrefixUWT.Result q R initial coefficient final where
  shifted_span : final.indices 91080+2*(initial.indices 0*initial.indices 0) ≤ final.indices 31
  values_span : final.indices 91081+2*initial.indices 0 ≤ final.indices 31
  shifted_upper : (shifted (initial.indices 0) final).IsUpperTriangular
  shifted_norm : ‖shifted (initial.indices 0) final‖ ≤ 4
  shift_error : ‖shifted (initial.indices 0) final-T (initial.indices 0) final‖ ≤ initial.registers 89/8
  values_diagonal : ∀ j : Fin (initial.indices 0),values (initial.indices 0) final j=shifted (initial.indices 0) final j j
  injective : Function.Injective (values (initial.indices 0) final)
  gap : ∀ i j : Fin (initial.indices 0),i≠j → initial.registers 89/(8*(initial.indices 0:ℝ)) ≤
    ‖values (initial.indices 0) final i-values (initial.indices 0) final j‖
  charpoly : (shifted (initial.indices 0) final).charpoly=
    ∏ j : Fin (initial.indices 0),(Polynomial.X-Polynomial.C (values (initial.indices 0) final j))

theorem jitter_correct (q R : ℕ) (initial coefficient input : MachineState)
    (hd : 0 < initial.registers 89) (hu : initial.registers 89 ≤ 1)
    (h : NLARootSeedPrefixUWT.Result q R initial coefficient input) :
    ∃ ticks final,execute NLASeedTriangularJitterAllocatedProgram.triangularJitterProgram ticks {input with pc:=0}=some final ∧
      Halted NLASeedTriangularJitterAllocatedProgram.triangularJitterProgram final ∧
      ticks ≤ 200*(initial.indices 0+1)^2 ∧ Result q R initial coefficient final := by
  let n:=initial.indices 0
  have hCount : input.indices 0=n := h.target.dimension.trans h.coefficient_output.count
  have hn : 0 < input.indices 0 := lt_of_lt_of_le (by decide) h.target.coefficient_data.dimension
  have hDelta : input.registers 90000=initial.registers 89 :=
    h.target.savedDelta.trans (h.coefficient_output.reals 89 (by decide))
  obtain ⟨ticks,final,he,hh,_,hClock,hJ⟩ := NLASeedTriangularJitterAllocated.triangularJitterProgram_correct
    {input with pc:=0} rfl hn (by simpa only [hCount] using h.t_span)
  have hFrame : Frame input final := by
    constructor
    · intro i hi
      rcases hi with hi|hi|hi|hi|hi|hi|hi|hi
      · subst i;exact hJ.dimension
      · subst i;exact hJ.metadata 34 (by decide) (by decide) (by decide)
      · subst i;exact hJ.bits
      · exact hJ.metadata i hi.1 (by omega) (by omega)
      all_goals subst i;exact hJ.high_indices _ (by decide) (Or.inl (by decide)) (by decide) (by decide)
    · exact hJ.real_frame 90000 (by decide)
    · exact hJ.prefix
    · exact hJ.frontier_mono
  have h63 := hJ.high_indices 91063 (by decide) (Or.inl (by decide)) (by decide) (by decide)
  have h64 := hJ.high_indices 91064 (by decide) (Or.inl (by decide)) (by decide) (by decide)
  have h65 := hJ.high_indices 91065 (by decide) (Or.inl (by decide)) (by decide) (by decide)
  have hFinal := h.transfer hFrame h63 h64 h65
  have hT : T n final=T n input := by
    unfold T
    rw [h65]
    exact NLARootSeedTriangularViews.readMatrix_prefix_eq n _ (input.indices 31) _ _ h.t_span hJ.prefix
  have hStrict := h.target.node_strictMono
  rw [h.coefficient_output.count] at hStrict
  have hOrderN : Monotone (fun j : Fin n=>(T n input j j).re) := by
    intro i j hij
    change (T n input i i).re ≤ (T n input j j).re
    calc
      _=(readComplex input.memory (input.indices 91051) i).re := congrArg Complex.re (h.diagonal i)
      _≤(readComplex input.memory (input.indices 91051) j).re := hStrict.monotone hij
      _=(T n input j j).re := (congrArg Complex.re (h.diagonal j)).symm
  have hOrder : Monotone (fun j : Fin (input.indices 0)=>
      (readMatrix input.memory (input.indices 91065) (input.indices 0) j j).re) := by
    exact order_resize n _ _ hCount.symm _ hOrderN
  have hUpperInput := upper_resize n _ _ hCount.symm input.memory h.upper
  have hUpper := hJ.upper hUpperInput
  have hGap := hJ.gap (by simpa only [hDelta] using hd.le) hOrder
  have hInjective := hJ.nodes_injective hn (by simpa only [hDelta] using hd) hOrder
  have hDisplacement := hJ.operator_displacement hn (by simpa only [hDelta] using hd.le)
  have hShiftError : ‖shifted n final-T n final‖ ≤ initial.registers 89/8 := by
    rw [hT]
    have hh := matrix_difference_resize _ n _ _ hCount final.memory input.memory
      (input.registers 90000/8) hDisplacement
    simpa only [shifted,T,hDelta] using hh
  have hShiftNorm : ‖shifted n final‖ ≤ 4 := by
    calc
      _=‖(shifted n final-T n final)+T n final‖ := by congr 1;abel
      _≤‖shifted n final-T n final‖+‖T n final‖ := norm_add_le _ _
      _≤4 := by linarith [hFinal.norm_t]
  have hCharpoly := hJ.charpoly hUpperInput
  refine ⟨ticks,final,he,hh,by simpa only [hCount] using hClock,
    ⟨hFinal,?_,?_,?_,hShiftNorm,hShiftError,?_,?_,?_,?_⟩⟩
  · rw [hJ.matrix_pointer,hJ.frontier,hCount];dsimp only [n];omega
  · rw [hJ.eigenvalue_pointer,hJ.frontier,hCount];dsimp only [n];omega
  · exact upper_resize _ n _ hCount _ hUpper
  · exact nodes_diagonal_resize _ n _ _ hCount _ hJ.nodes
  · exact nodes_injective_resize _ n _ hCount _ hInjective
  · have hg := gap_resize _ n _ hCount _ (input.registers 90000/(8*(input.indices 0:ℝ))) hGap
    rw [hCount,hDelta] at hg
    exact hg
  · exact charpoly_resize _ n _ _ hCount _ hCharpoly

end NLARootSeedPrefixJitter
end
