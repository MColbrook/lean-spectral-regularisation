module

public import SpectralRegularisation.Implementation.RootOldPoleDirectionProductsPreludeWork

@[expose] public section

/-! Actual Xq and Y-transpose*q calls, retaining Y-transpose and Xq
through every later write. The second result is the ordinary row q^T Y. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleDirectionProductsVectors
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAMatrixMemoryRefinement NLAIndividualMatrixVector
  NLARootOldPoleDirectionProductsProgram NLARootOldPoleDirectionProductsCache
  NLARootOldPoleDirectionProductsState NLARootOldPoleDirectionProductsSSA
  NLARootOldPoleDirectionProductsGeometry
open scoped Matrix

def vectorSources : List Program := [program uAssignments,NLAOrdinaryRectangularProductProgram.matrixProgram,
  program rowAssignments,NLAOrdinaryRectangularProductProgram.matrixProgram]

structure Result (initial final : MachineState) : Prop where
  cache : Cache initial final
  frame : Frame (initial.indices 31)
    (initial.indices 31+2*(initial.indices 0*initial.indices 0)+4*initial.indices 0) initial final
  transpose_words : readMatrix final.memory (initial.indices 31) (initial.indices 0)=
    (NLARootOldPoleDirectionProducts.sourceY initial).transpose
  u_words : readVector (initial.indices 0) final.memory (initial.indices 31+2*(initial.indices 0*initial.indices 0))=
    NLARootOldPoleDirectionProducts.sourceX initial *ᵥ NLARootOldPoleDirectionProducts.sourceQ initial
  row_words : readVector (initial.indices 0) final.memory
      (initial.indices 31+2*(initial.indices 0*initial.indices 0)+2*initial.indices 0)=
    NLARootOldPoleDirectionProducts.sourceQ initial ᵥ* NLARootOldPoleDirectionProducts.sourceY initial

theorem vectors_correct (initial before : MachineState)
    (hP : NLARootOldPoleDirectionProductsPrelude.Result initial before)
    (hX : initial.indices 91088+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hQ : initial.indices 91092+2*initial.indices 0 ≤ initial.indices 31) :
    ∃ final,ChainExecution vectorSources before
        (2*NLAOrdinaryRectangularProductProgram.clock 1 (initial.indices 0)+14) final ∧ Result initial final := by
  obtain ⟨uArgs,heUA,hhUA,hCUA,hFUA,hMUA,hEqUA⟩:=setter_correct initial before uAssignments (by simp) hP.cache
  have hPortsU : uArgs.indices 47000=initial.indices 0 ∧ uArgs.indices 47001=1 ∧
      uArgs.indices 47002=initial.indices 91088 ∧ uArgs.indices 47003=initial.indices 91092 ∧
      uArgs.indices 47004=initial.indices 31+2*(initial.indices 0*initial.indices 0) := by
    rw [hEqUA];exact u_values (hP.cache.transfer (fun _ _ => rfl))
  obtain ⟨uDone,heU,hhU,hU⟩:=NLARootOldPoleDirectionProductsCalls.matrixVector_correct
    (initial.indices 91088) (initial.indices 91092) (initial.indices 31+2*(initial.indices 0*initial.indices 0))
      initial uArgs hCUA hPortsU.1 hPortsU.2.1 hPortsU.2.2.1 hPortsU.2.2.2.1 hPortsU.2.2.2.2
      (by omega) (by omega) (by omega) (by omega)
  have hBeforeU:=hP.frame.trans hFUA
  have hXU : readMatrix uArgs.memory (initial.indices 91088) (initial.indices 0)=
      NLARootOldPoleDirectionProducts.sourceX initial :=
    NLARootSeedTriangularViews.readMatrix_prefix_eq _ _ _ _ _ hX
      (fun a ha => hBeforeU.memory a (Or.inl ha))
  have hQU : readVector (initial.indices 0) uArgs.memory (initial.indices 91092)=
      NLARootOldPoleDirectionProducts.sourceQ initial :=
    vector_prefix _ _ _ _ _ hQ (fun a ha => hBeforeU.memory a (Or.inl ha))
  have hUWords : readVector (initial.indices 0) uDone.memory
      (initial.indices 31+2*(initial.indices 0*initial.indices 0))=
      NLARootOldPoleDirectionProducts.sourceX initial *ᵥ NLARootOldPoleDirectionProducts.sourceQ initial := by
    rw [hU.words,hXU,hQU]
  have hTU : readMatrix uDone.memory (initial.indices 31) (initial.indices 0)=
      (NLARootOldPoleDirectionProducts.sourceY initial).transpose := by
    rw [NLARootSeedTriangularViews.readMatrix_prefix_eq _ _
      (initial.indices 31+2*(initial.indices 0*initial.indices 0)) uDone.memory uArgs.memory
      (by omega) (fun a ha => hU.memory a (Or.inl ha)),hMUA,hP.transpose_words]
  obtain ⟨rowArgs,heRA,hhRA,hCRA,hFRA,hMRA,hEqRA⟩:=setter_correct initial uDone rowAssignments (by simp) hU.cache
  have hPortsR : rowArgs.indices 47000=initial.indices 0 ∧ rowArgs.indices 47001=1 ∧
      rowArgs.indices 47002=initial.indices 31 ∧ rowArgs.indices 47003=initial.indices 91092 ∧
      rowArgs.indices 47004=initial.indices 31+2*(initial.indices 0*initial.indices 0)+2*initial.indices 0 := by
    rw [hEqRA];exact row_values (hU.cache.transfer (fun _ _ => rfl))
  obtain ⟨final,heR,hhR,hR⟩:=NLARootOldPoleDirectionProductsCalls.matrixVector_correct
    (initial.indices 31) (initial.indices 91092)
      (initial.indices 31+2*(initial.indices 0*initial.indices 0)+2*initial.indices 0)
      initial rowArgs hCRA hPortsR.1 hPortsR.2.1 hPortsR.2.2.1 hPortsR.2.2.2.1 hPortsR.2.2.2.2
      (by omega) (by omega) (by omega) (by omega)
  have hBeforeR:=hBeforeU.trans (hU.frame.trans hFRA)
  have hQR : readVector (initial.indices 0) rowArgs.memory (initial.indices 91092)=
      NLARootOldPoleDirectionProducts.sourceQ initial :=
    vector_prefix _ _ _ _ _ hQ (fun a ha => hBeforeR.memory a (Or.inl ha))
  have hTR : readMatrix rowArgs.memory (initial.indices 31) (initial.indices 0)=
      (NLARootOldPoleDirectionProducts.sourceY initial).transpose := by rw [hMRA,hTU]
  have hRowWords : readVector (initial.indices 0) final.memory
      (initial.indices 31+2*(initial.indices 0*initial.indices 0)+2*initial.indices 0)=
      NLARootOldPoleDirectionProducts.sourceQ initial ᵥ* NLARootOldPoleDirectionProducts.sourceY initial := by
    rw [hR.words,hTR,hQR,transposed_column_row]
  have hFinalU : readVector (initial.indices 0) final.memory
      (initial.indices 31+2*(initial.indices 0*initial.indices 0))=
      NLARootOldPoleDirectionProducts.sourceX initial *ᵥ NLARootOldPoleDirectionProducts.sourceQ initial := by
    rw [vector_prefix _ _ (initial.indices 31+2*(initial.indices 0*initial.indices 0)+2*initial.indices 0)
      rowArgs.memory final.memory (by omega) (fun a ha => hR.memory a (Or.inl ha)),hMRA,hUWords]
  have hFinalT : readMatrix final.memory (initial.indices 31) (initial.indices 0)=
      (NLARootOldPoleDirectionProducts.sourceY initial).transpose := by
    rw [NLARootSeedTriangularViews.readMatrix_prefix_eq _ _
      (initial.indices 31+2*(initial.indices 0*initial.indices 0)+2*initial.indices 0)
      final.memory rowArgs.memory (by omega) (fun a ha => hR.memory a (Or.inl ha)),hTR]
  have heUA5 : execute (program uAssignments) 5 {before with pc:=0}=some uArgs := by
    simpa only [assignment_lengths.2.1] using heUA
  have heRA5 : execute (program rowAssignments) 5 {uDone with pc:=0}=some rowArgs := by
    simpa only [assignment_lengths.2.2.1] using heRA
  refine ⟨final,?_,⟨hR.cache,hBeforeR.trans hR.frame,hFinalT,hFinalU,hRowWords⟩⟩
  have hTicks : 5+1+(NLAOrdinaryRectangularProductProgram.clock 1 (initial.indices 0)+1+
      (5+1+(NLAOrdinaryRectangularProductProgram.clock 1 (initial.indices 0)+1+0)))=
      2*NLAOrdinaryRectangularProductProgram.clock 1 (initial.indices 0)+14 := by omega
  rw [←hTicks]
  exact .cons _ _ before uArgs final 5 _ heUA5 hhUA
    (.cons _ _ uArgs uDone final _ _ heU hhU
      (.cons _ _ uDone rowArgs final 5 _ heRA5 hhRA
        (.cons _ [] rowArgs final final _ 0 heR hhR (.nil final))))

end NLARootOldPoleDirectionProductsVectors
end
