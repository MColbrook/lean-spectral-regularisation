module

public import SpectralRegularisation.Implementation.SelectedCofactorBatchVectorWork
public import SpectralRegularisation.Implementation.SelectedCofactorBatchCopyWork
public import SpectralRegularisation.Implementation.SelectedCofactorBatchInvariantWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLASelectedCofactorBatchCompletion
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLASelectedCofactorBatchLayout NLASelectedCofactorBatchWords
open NLASelectedCofactorBatchMeaning NLASelectedCofactorBatchInvariant

theorem current_certified (column : Bool) (k count table output node tv tc : ℕ)
    (original s v t : MachineState)
    (hv : NLASelectedCofactorBatchVector.Output column k count table output node tv s v)
    (hc : NLASelectedCofactorBatchCopy.Output column k count table output node tc v t)
    (hNode : node<count) (hSep : table+2*count*k*k≤ output)
    (hPrefix : ∀x,x<output → s.memory x=original.memory x) :
    Certified column k table output node original.memory t.memory := by
  intro hk
  obtain ⟨row,col,hRow,hCol,hMax,hFirst,hValues⟩:=result_selected column k
    (matrixBase k table node) (workBase count k output) s v hv.result hk
  have hM : NLAAdjugateMinorAlgebra.matrixWords s.memory (matrixBase k table node) k=
      nodeMatrix k table node original.memory :=
    matrixWords_prefix k (matrixBase k table node) output original.memory s.memory
      (matrix_before_output count k table output node hSep hNode) hPrefix
  refine ⟨row,col,?_,?_,?_⟩
  · simpa only [hM] using hMax
  · simpa only [hM] using hFirst
  · intro i
    have hValue : readComplex v.memory
        (selectedBase column k (workBase count k output)) i.val=
        selectedValue column (nodeMatrix k table node original.memory).adjugate row col i := by
      simpa only [readComplex_polynomial,hM] using hValues i
    exact (hc.values i).trans hValue

theorem previous_certified (column : Bool)
    (k count table output node oldNode tv tc : ℕ) (original s v t : MachineState)
    (hv : NLASelectedCofactorBatchVector.Output column k count table output node tv s v)
    (hc : NLASelectedCofactorBatchCopy.Output column k count table output node tc v t)
    (hNode : node<count) (hOld : oldNode<node)
    (h : Certified column k table output oldNode original.memory s.memory) :
    Certified column k table output oldNode original.memory t.memory := by
  intro hk
  obtain ⟨row,col,hMax,hFirst,hValues⟩:=h hk
  refine ⟨row,col,hMax,hFirst,?_⟩
  intro i
  have hOldCount : oldNode<count := by omega
  have hCopy := past_row_preserved k output oldNode node i.val v.memory t.memory
    hOld i.isLt hc.memory
  have hVector := row_preserved_below_work count k output oldNode i.val s.memory v.memory
    hOldCount i.isLt (fun x hx=>hv.result.memoryFrame x (Or.inl hx))
  exact hCopy.trans (hVector.trans (hValues i))

theorem memory_after_calls (column : Bool) (k count table output node tv tc : ℕ)
    (s v t : MachineState)
    (hv : NLASelectedCofactorBatchVector.Output column k count table output node tv s v)
    (hc : NLASelectedCofactorBatchCopy.Output column k count table output node tc v t)
    (hNode : node<count) :
    ∀x,x<output ∨ finalEnd count k output≤ x → t.memory x=s.memory x := by
  intro x hx
  have hB:=workBase_ge count k output
  have hEnd:=finalEnd_ge_work count k output
  have hRow:=rowBase_ge k output node
  have hRowEnd:=row_end_before_work count k output node hNode
  have hxVector : x<workBase count k output ∨
      NLAAdjugateVectorLayout.vectorEnd k (workBase count k output)≤ x := by
    change x<workBase count k output ∨ finalEnd count k output≤ x
    omega
  have hxCopy : x<rowBase k output node ∨ rowBase k output node+2*k≤ x := by omega
  exact (hc.memory x hxCopy).trans (hv.result.memoryFrame x hxVector)

end NLASelectedCofactorBatchCompletion
