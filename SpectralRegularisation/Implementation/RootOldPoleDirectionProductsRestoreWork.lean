module

public import SpectralRegularisation.Implementation.RootOldPoleDirectionProductsVectorsWork

@[expose] public section

/-! Actual ordinary restoration/publication of u and the ordinary dual row.
Every old prefix/high/REAL8 frame and the current Y-transpose remain true. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleDirectionProductsRestore
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLARootOldPoleDirectionProductsProgram NLARootOldPoleDirectionProductsCache
  NLARootOldPoleDirectionProductsState NLARootOldPoleDirectionProductsSSA

def restoreSources : List Program := [program restoreAssignments]

theorem restore_correct (initial before : MachineState)
    (hR : NLARootOldPoleDirectionProductsVectors.Result initial before) :
    ∃ final,ChainExecution restoreSources before 27 final ∧ NLARootOldPoleDirectionProducts.Result initial final := by
  obtain ⟨final,he,hh,hC,hF,hM,hEq⟩:=setter_correct initial before restoreAssignments (by simp) hR.cache
  have hValues : final.indices 0=initial.indices 0 ∧ final.indices 4500=initial.indices 4500 ∧
      final.indices 31=initial.indices 31+2*(initial.indices 0*initial.indices 0)+4*initial.indices 0 ∧
      final.indices 91094=initial.indices 31+2*(initial.indices 0*initial.indices 0) ∧
      final.indices 91095=initial.indices 31+2*(initial.indices 0*initial.indices 0)+2*initial.indices 0 ∧
      final.indices 91096=initial.indices 31+2*(initial.indices 0*initial.indices 0)+4*initial.indices 0 := by
    rw [hEq];exact restore_values initial {before with pc:=0} (hR.cache.transfer (fun _ _ => rfl))
  rcases hValues with ⟨h0,hBits,hFront,hU,hRow,hEnd⟩
  have hFullFrame:=hR.frame.trans hF
  have he26 : execute (program restoreAssignments) 26 {before with pc:=0}=some final := by
    simpa only [assignment_lengths.2.2.2] using he
  refine ⟨final,?_,?_⟩
  · exact .cons _ [] before final final 26 0 he26 hh (.nil final)
  · refine {
      dimension:=h0
      u_pointer:=hU
      row_pointer:=hRow
      end_pointer:=hEnd
      frontier:=hFront.trans hEnd.symm
      bits:=hBits
      metadata:=?_
      high_indices:=?_
      reals:=hFullFrame.reals
      memory:=?_
      transpose_words:=?_
      u_words:=?_
      row_words:=?_}
    · intro i hi hj h31
      rw [hEq]
      exact restore_metadata initial {before with pc:=0} (hR.cache.transfer (fun _ _ => rfl)) i hi hj h31
    · intro i hi hout h94 h95 h96
      exact hFullFrame.indices i ⟨hi,hout,h94,h95,h96⟩
    · intro a ha
      exact hFullFrame.memory a (by simpa only [hFront] using ha)
    · simpa only [hM] using hR.transpose_words
    · simpa only [hM,hU] using hR.u_words
    · simpa only [hM,hRow] using hR.row_words

end NLARootOldPoleDirectionProductsRestore
end
