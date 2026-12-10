module

public import SpectralRegularisation.Implementation.RootSeedColumnNormalizationAllocatedPostWork
public import SpectralRegularisation.Implementation.RootSeedColumnNormalizationMeaningWork

@[expose] public section

/-! Executed metadata restoration publishes the normalized pair. The two
inverse products are derived from the actual stored scaling factors and
word identities, independently of the final Result being constructed. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedColumnNormalizationAllocatedRestore
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler Matrix
  NLAMatrixMemoryRefinement NLARootSeedPhysicalGramVector
  NLARootSeedColumnNormalizationAllocatedProgram NLARootSeedColumnNormalizationAllocatedCache
  NLARootSeedColumnNormalizationAllocatedState NLARootSeedColumnNormalizationAllocatedSSA
  NLARootSeedColumnNormalizationAlgebra NLARootSeedColumnNormalization

def restoreSources : List Program := [program restoreAssignments]

theorem restore_correct (initial before : MachineState)
    (hP : NLARootSeedColumnNormalizationAllocatedPost.Result (initial.indices 31) initial before)
    (hYX : sourceY initial*sourceX initial=1) (hXY : sourceX initial*sourceY initial=1) :
    ∃ final,ChainExecution restoreSources before 28 final ∧ Result initial final := by
  obtain ⟨final,he,hh,hC,hS,hF,hM,hEq⟩:=setter_correct (initial.indices 0) (initial.indices 31)
    initial before restoreAssignments (by simp) hP.cache hP.storage
  have hValues : final.indices 0=initial.indices 0 ∧ final.indices 4500=initial.indices 4500 ∧
      final.indices 31=before.indices 104166 ∧ final.indices 91088=before.indices 104164 ∧
      final.indices 91089=before.indices 104163 ∧ final.indices 91090=before.indices 104165 ∧
      final.indices 91091=before.indices 104166 := by
    rw [hEq]
    exact restore_values initial {before with pc:=0} (hP.cache.transfer (fun _ _ => rfl))
  rcases hValues with ⟨h0,hBits,hFront,hX,hY,hFactors,hEnd⟩
  have hx := hX.trans hP.storage.right
  have hy := hY.trans hP.storage.dual
  have hf := hFactors.trans hP.storage.factors
  have hePtr := hEnd.trans hP.storage.frontier
  have hfr := hFront.trans hP.storage.frontier
  have hPositive : ∀ j : Fin (initial.indices 0),0 < factor final j := by
    intro j
    simpa only [factor,hf,hM] using hP.factor_positive j
  have hXmatrix : outputX initial final=sourceX initial*diagonal
      (fun j : Fin (initial.indices 0) => (((factor final j)⁻¹:ℝ):ℂ)) := by
    ext i j
    simpa only [outputX,hx,hM,factor,hf,Matrix.mul_diagonal,Complex.ofReal_inv,div_eq_mul_inv] using
      hP.right_words i j
  have hYmatrix : outputY initial final=diagonal
      (fun i : Fin (initial.indices 0) => ((factor final i:ℝ):ℂ))*sourceY initial := by
    ext i j
    simpa only [outputY,hy,hM,factor,hf,Matrix.diagonal_mul] using hP.dual_words i j
  have hInverse:=inverse_pair_rescaled (sourceX initial) (sourceY initial)
    (fun j : Fin (initial.indices 0) => factor final j) hPositive hYX hXY
  have hFullFrame:=hP.frame.trans hF
  have he27 : execute (program restoreAssignments) 27 {before with pc:=0}=some final := by
    simpa only [assignment_lengths.2.2.2.2.2] using he
  refine ⟨final,?_,?_⟩
  · exact .cons _ [] before final final 27 0 he27 hh (.nil final)
  · refine {
      dimension:=h0
      x_pointer:=hx
      y_pointer:=hy
      factors_pointer:=hf
      end_pointer:=hePtr
      frontier:=hfr.trans hePtr.symm
      bits:=hBits
      metadata:=?_
      high_indices:=?_
      reals:=hFullFrame.reals
      memory:=?_
      factor_positive:=hPositive
      factor_imaginary_zero:=?_
      right_words:=?_
      dual_words:=?_
      column_window:=?_
      inverse_left:=?_
      inverse_right:=?_}
    · intro i hi hj h31
      rw [hEq]
      exact restore_metadata initial {before with pc:=0} (hP.cache.transfer (fun _ _ => rfl)) i hi hj h31
    · intro i hi hout h88 h89 h90 h91
      exact hFullFrame.indices i ⟨hi,hout,h88,h89,h90,h91⟩
    · intro a ha
      apply hFullFrame.memory a
      simpa only [hfr] using ha
    · intro j
      simpa only [hf,hM] using hP.factor_imaginary j
    · intro i j
      simpa only [outputX,hx,hM,factor,hf] using hP.right_words i j
    · intro i j
      simpa only [outputY,hy,hM,factor,hf] using hP.dual_words i j
    · intro j
      simpa only [hx,hM] using hP.column_window j
    · rw [hXmatrix,hYmatrix]
      exact hInverse.1
    · rw [hXmatrix,hYmatrix]
      exact hInverse.2

end NLARootSeedColumnNormalizationAllocatedRestore
end
