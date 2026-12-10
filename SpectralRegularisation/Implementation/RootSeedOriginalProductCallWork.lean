module

public import SpectralRegularisation.Implementation.RootSeedOriginalProductsProgramWork
public import SpectralRegularisation.Implementation.RootSeedTriangularJoinWork

@[expose] public section

/-! One actually executed original-basis product call. The direct cubic
kernel, compiler and ordinary matrix-word proof are reused unchanged.
All arguments are indices of natural registers, fixed by the six-call code. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedOriginalProductCall
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAMatrixMemoryRefinement NLARootSeedOriginalProductsProgram

theorem matrix_prefix (n base boundary : ℕ) (initial final : ℕ → ℝ)
    (hSpan : base+2*(n*n) ≤ boundary) (hm : ∀ x,x < boundary → final x=initial x) :
    readMatrix final base n=readMatrix initial base n := by
  ext i j
  have hlt := rowMajor_lt n i.val j.val i.is_lt j.is_lt
  change Complex.mk (final (base+2*(n*i.val+j.val))) (final (base+2*(n*i.val+j.val)+1))=
    Complex.mk (initial (base+2*(n*i.val+j.val))) (initial (base+2*(n*i.val+j.val)+1))
  rw [hm _ (by omega),hm _ (by omega)]

theorem product_step (left right output : ℕ) (initial : MachineState)
    (hLeftReg : 47200 ≤ left) (hRightReg : 47200 ≤ right) (hOutputReg : 47200 ≤ output)
    (hz : initial.indices 102090=0)
    (hLeft : initial.indices left+2*(initial.indices 102000*initial.indices 102000) ≤ initial.indices output)
    (hRight : initial.indices right+2*(initial.indices 102000*initial.indices 102000) ≤ initial.indices output) :
    ∃ ticks final,ChainExecution (productSources left right output) initial ticks final ∧
      ticks ≤ 60*(initial.indices 102000+1)^3 ∧
      readMatrix final.memory (initial.indices output) (initial.indices 102000)=
        readMatrix initial.memory (initial.indices left) (initial.indices 102000)*
          readMatrix initial.memory (initial.indices right) (initial.indices 102000) ∧
      (∀ x,x < initial.indices output ∨
        initial.indices output+2*(initial.indices 102000*initial.indices 102000) ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,47200 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,8 ≤ i → final.registers i=initial.registers i) := by
  let args := productArguments left right output
  let prepared := run args {initial with pc:=0}
  have hSetup := program_correct args {initial with pc:=0} rfl
  have hLength : args.length=5 := (assignment_lengths.2.2.2 left right output)
  have hSetupExec : execute (program args) 5 {initial with pc:=0}=some prepared := by
    simpa only [hLength] using hSetup.1
  have hABI := product_arguments {initial with pc:=0} left right output hz hLeftReg hRightReg hOutputReg
  have hm : prepared.memory=initial.memory := run_memory args {initial with pc:=0}
  have hr : prepared.registers=initial.registers := run_reals args {initial with pc:=0}
  obtain ⟨final,he,hh,hpc,h0,h15,h16,hProduct,hMemory,hIndices,hReals⟩ :=
    NLARootSeedOrdinaryMatrixProduct.squareProgram_correct (initial.indices 102000)
      (initial.indices left) (initial.indices right) (initial.indices output) {prepared with pc:=0}
      rfl hABI.1 hABI.2.1 hABI.2.2.1 hABI.2.2.2.1 hABI.2.2.2.2 hLeft hRight
  let ticks := 5+1+(NLAOrdinaryRectangularProductProgram.clock (initial.indices 102000) (initial.indices 102000)+1+0)
  refine ⟨ticks,final,?_,?_,?_,?_,?_,?_⟩
  · exact .cons _ _ initial prepared final 5 _ hSetupExec hSetup.2.1
      (.cons _ [] prepared final final _ 0 he hh (.nil final))
  · have hc := NLARootSeedOrdinaryMatrixProduct.squareClock_le (initial.indices 102000)
    have hp : 0 < (initial.indices 102000+1)^3 := pow_pos (by omega) 3
    dsimp only [ticks]
    omega
  · simpa only [hm] using hProduct
  · intro x hx
    exact (hMemory x hx).trans (congrFun hm x)
  · intro i hi
    exact (hIndices i hi).trans (product_index_frame {initial with pc:=0} left right output i (by omega))
  · intro i hi
    exact (hReals i hi).trans (congrFun hr i)

end NLARootSeedOriginalProductCall
end
