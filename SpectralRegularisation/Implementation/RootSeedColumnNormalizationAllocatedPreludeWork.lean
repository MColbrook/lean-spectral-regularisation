module

public import SpectralRegularisation.Implementation.RootSeedColumnNormalizationAllocatedTransposeWork
public import SpectralRegularisation.Implementation.RootSeedColumnNormalizationAllocatedSSAWork

@[expose] public section

/-! Actual first six stages: capture/allocation, X transpose, Y transpose
through the future X buffer, and a second Y transpose into the dual buffer.
The resulting source rows and copied dual come from actual initial words. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedColumnNormalizationAllocatedPrelude
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler Matrix
  NLAMatrixMemoryRefinement NLARootSeedPhysicalGramVector
  NLARootSeedColumnNormalizationAllocatedProgram NLARootSeedColumnNormalizationAllocatedCache
  NLARootSeedColumnNormalizationAllocatedState NLARootSeedColumnNormalizationAllocatedSSA

def prefixSources : List Program := [program saveAssignments,
  NLAOrdinaryRectangularTransposeProgram.transposeProgram,program yTransposeAssignments,
  NLAOrdinaryRectangularTransposeProgram.transposeProgram,program yCopyAssignments,
  NLAOrdinaryRectangularTransposeProgram.transposeProgram]

structure Result (n front : ℕ) (initial final : MachineState) : Prop where
  cache : Cache initial final
  storage : Storage n front final
  frame : Frame front (front+8*(n*n)+2*n) initial final
  source_rows : ∀ j : Fin n,outputColumn n front final.memory j=
    matrixColumn n (initial.indices 91084) initial.memory j
  dual_matrix : readMatrix final.memory (front+4*(n*n)) n=
    readMatrix initial.memory (initial.indices 91085) n

theorem prelude_correct (n front : ℕ) (initial : MachineState) (hPositive : 1 ≤ n) (hp : initial.pc=0)
    (hn : initial.indices 0=n) (hb : initial.indices 31=front)
    (hX : initial.indices 91084+2*(n*n) ≤ front)
    (hY : initial.indices 91085+2*(n*n) ≤ front) :
    ∃ ticks final,ChainExecution prefixSources initial ticks final ∧
      ticks ≤ 3*NLAOrdinaryRectangularTransposeProgram.transposeClock n n+53 ∧
      Result n front initial final := by
  obtain ⟨saved,heS,hhS,hCS,hSS,hFS,hMS,hIS⟩:=save_correct n front initial hp hn hb
  have hSepX : NLARootSeedColumnTransposeExact.DisjointSpan n n (initial.indices 91084) front := by
    right;exact ⟨by nlinarith,hPositive⟩
  obtain ⟨tX,xt,heX,hhX,htX,hXT⟩:=
    NLARootSeedColumnNormalizationAllocatedTranspose.transpose_correct n (initial.indices 91084) front front
      initial saved hCS hSS hIS hSepX (by omega) (by nlinarith)
  obtain ⟨setY,heSetY,hhSetY,hCY,hSY,hFY,hMY,hEqY⟩:=setter_correct n front initial xt
    yTransposeAssignments (by simp) hXT.cache hXT.storage
  have hInputY : NLAOrdinaryRectangularTransposeData.Inputs n n (initial.indices 91085)
      (front+6*(n*n)) {setY with pc:=0} := by
    rw [hEqY]
    have hc : Cache initial {xt with pc:=0}:=hXT.cache.transfer (fun _ _ => rfl)
    have hs : Storage n front {xt with pc:=0}:=hXT.storage.transfer (fun _ _ => rfl)
    rcases y_transpose_values hc hn hs with ⟨hr,hc,hs,ho⟩
    exact ⟨hr,hc,hs,ho⟩
  have hSepY : NLARootSeedColumnTransposeExact.DisjointSpan n n (initial.indices 91085) (front+6*(n*n)) := by
    right;exact ⟨by nlinarith,hPositive⟩
  obtain ⟨tY,yt,heY,hhY,htY,hYT⟩:=
    NLARootSeedColumnNormalizationAllocatedTranspose.transpose_correct n (initial.indices 91085) (front+6*(n*n)) front
      initial setY hCY hSY hInputY hSepY (by nlinarith) (by nlinarith)
  obtain ⟨setCopy,heSetCopy,hhSetCopy,hCC,hSC,hFC,hMC,hEqC⟩:=setter_correct n front initial yt
    yCopyAssignments (by simp) hYT.cache hYT.storage
  have hInputC : NLAOrdinaryRectangularTransposeData.Inputs n n (front+6*(n*n))
      (front+4*(n*n)) {setCopy with pc:=0} := by
    rw [hEqC]
    have hc : Cache initial {yt with pc:=0}:=hYT.cache.transfer (fun _ _ => rfl)
    have hs : Storage n front {yt with pc:=0}:=hYT.storage.transfer (fun _ _ => rfl)
    rcases y_copy_values hc hn hs with ⟨hr,hc,hs,ho⟩
    exact ⟨hr,hc,hs,ho⟩
  have hSepC : NLARootSeedColumnTransposeExact.DisjointSpan n n (front+6*(n*n)) (front+4*(n*n)) := by
    left;nlinarith
  obtain ⟨tC,copied,heC,hhC,htC,hCopy⟩:=
    NLARootSeedColumnNormalizationAllocatedTranspose.transpose_correct n (front+6*(n*n)) (front+4*(n*n)) front
      initial setCopy hCC hSC hInputC hSepC (by nlinarith) (by nlinarith)
  have hBeforeY : Frame front (front+8*(n*n)+2*n) initial setY:=hFS.trans (hXT.frame.trans hFY)
  have hYold : readMatrix setY.memory (initial.indices 91085) n=
      readMatrix initial.memory (initial.indices 91085) n :=
    NLARootSeedTriangularViews.readMatrix_prefix_eq n _ front _ _ hY
      (fun a ha => hBeforeY.memory a (Or.inl ha))
  have hYtmp : readMatrix yt.memory (front+6*(n*n)) n=
      (readMatrix initial.memory (initial.indices 91085) n)ᵀ := by
    rw [hYT.matrix,hYold]
  have hCopied : readMatrix copied.memory (front+4*(n*n)) n=
      readMatrix initial.memory (initial.indices 91085) n := by
    rw [hCopy.matrix,hMC,hYtmp,Matrix.transpose_transpose]
  have hRowsXT (j : Fin n) : outputColumn n front xt.memory j=
      matrixColumn n (initial.indices 91084) initial.memory j := by
    rw [hXT.rows j,hMS]
  have hRowsYT (j : Fin n) : outputColumn n front yt.memory j=
      matrixColumn n (initial.indices 91084) initial.memory j := by
    rw [output_column_prefix_eq n front (front+6*(n*n)) yt.memory setY.memory
      (by nlinarith) (fun a ha => hYT.memory a (Or.inl ha)) j,hMY]
    exact hRowsXT j
  have hRowsCopied (j : Fin n) : outputColumn n front copied.memory j=
      matrixColumn n (initial.indices 91084) initial.memory j := by
    rw [output_column_prefix_eq n front (front+4*(n*n)) copied.memory setCopy.memory
      (by nlinarith) (fun a ha => hCopy.memory a (Or.inl ha)) j,hMC]
    exact hRowsYT j
  have heSetY4 : execute (program yTransposeAssignments) 4 {xt with pc:=0}=some setY := by
    simpa only [assignment_lengths.2.1] using heSetY
  have heSetCopy4 : execute (program yCopyAssignments) 4 {yt with pc:=0}=some setCopy := by
    simpa only [assignment_lengths.2.2.1] using heSetCopy
  refine ⟨39+1+(tX+1+(4+1+(tY+1+(4+1+(tC+1+0))))),copied,?_,?_,?_⟩
  · exact .cons _ _ initial saved copied 39 _ heS hhS
      (.cons _ _ saved xt copied tX _ heX hhX
        (.cons _ _ xt setY copied 4 _ heSetY4 hhSetY
          (.cons _ _ setY yt copied tY _ heY hhY
            (.cons _ _ yt setCopy copied 4 _ heSetCopy4 hhSetCopy
              (.cons _ [] setCopy copied copied tC 0 heC hhC (.nil copied))))))
  · omega
  · exact {
      cache:=hCopy.cache
      storage:=hCopy.storage
      frame:=hBeforeY.trans (hYT.frame.trans (hFC.trans hCopy.frame))
      source_rows:=hRowsCopied
      dual_matrix:=hCopied}

end NLARootSeedColumnNormalizationAllocatedPrelude
end
