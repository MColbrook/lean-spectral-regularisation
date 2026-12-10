module

public import SpectralRegularisation.Implementation.OrdinaryMatrixAppendRowWork
public import SpectralRegularisation.Implementation.OrdinaryMatrixAppendSetupWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLAOrdinaryMatrixAppendBody
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAOrdinaryMatrixAppendProgram NLAOrdinaryMatrixAppendInvariant
open NLAOrdinaryMatrixAppendControl NLAOrdinaryMatrixAppendRow NLAOrdinaryMatrixAppendSetup

theorem body_execute (rows count source tail output row : ℕ) (initial s : MachineState)
    (hr : row< rows) (hSource : source+rows*(2*count)≤ output) (hTail : tail+2*rows≤ output)
    (hp : s.pc=address 2) (hInv : Invariant rows count source tail output initial row s) :
    ∃ticks t,execute matrixProgram ticks s=some t ∧ ticks≤19*(count+1)+90 ∧
      matrixProgram[t.pc]?=some (.indexAdd 49705 49705 49791 (address 1)) ∧
      t.indices 49705=row ∧ t.indices 49700=rows ∧ t.indices 49791=1 ∧
      Invariant rows count source tail output initial (row+1)
        (countedLoopBump t 49705 49791 (address 1)) := by
  have hPrefix:=input_prefix rows count source tail output row initial s hInv
  have hsEnd:=source_row_before_output rows count source output row hr hSource
  have htEnd:=tail_row_before_output rows tail output row hr hTail
  have hSourceValues (i : ℕ) (hi : i< count) :
      readComplex s.memory (source+row*(2*count)) i=
        readComplex initial.memory source (row*count+i) :=
    (read_prefix initial.memory s.memory _ i output hPrefix (by omega)).trans
      (read_row_address initial.memory source count row i)
  have hTailValue : readComplex s.memory (tail+2*row) 0=
      readComplex initial.memory tail row := by
    have h:=read_prefix initial.memory s.memory (tail+2*row) 0 output hPrefix (by omega)
    have hg:=read_row_address initial.memory tail 1 row 0
    exact h.trans (by simpa only [Nat.mul_one,Nat.add_zero,Nat.mul_comm] using hg)
  obtain ⟨tc,copied,ec,pc,cc,cacheC,valuesC,tailC,mc,ic,rc⟩:=
    row_execute rows count source tail output row hr s hp hInv.cached hSource hTail
  have hEntries : ∀j,j< row+1 → ∀i,i< count →
      readComplex copied.memory output (j*(count+1)+i)=
        readComplex initial.memory source (j*count+i) := by
    intro j hj i hi
    by_cases hPrev : j< row
    · have hMul:=Nat.mul_le_mul_right (count+1) (show j+1≤ row by omega)
      have hKeep:=read_prefix s.memory copied.memory output (j*(count+1)+i)
        (output+row*(2*(count+1))) (fun z hz=>mc z (Or.inl hz)) (by nlinarith only [hMul,hi])
      exact hKeep.trans (hInv.entries j hPrev i hi)
    · have heq : j=row := by omega
      subst j
      exact (read_row_address copied.memory output (count+1) row i).symm.trans
        ((valuesC i hi).trans (hSourceValues i hi))
  have hTails : ∀j,j< row+1 →
      readComplex copied.memory output (j*(count+1)+count)=
        readComplex initial.memory tail j := by
    intro j hj
    by_cases hPrev : j< row
    · have hMul:=Nat.mul_le_mul_right (count+1) (show j+1≤ row by omega)
      have hKeep:=read_prefix s.memory copied.memory output (j*(count+1)+count)
        (output+row*(2*(count+1))) (fun z hz=>mc z (Or.inl hz)) (by nlinarith only [hMul])
      exact hKeep.trans (hInv.tails j hPrev)
    · have heq : j=row := by omega
      subst j
      exact (read_row_address copied.memory output (count+1) row count).symm.trans
        (tailC.trans hTailValue)
  obtain ⟨t,et,hAt,hCounter,hRows,hOne,hCached,hMemory,hReal,hIndex⟩:=
    advance_execute rows count source tail output row copied pc cacheC
  have eAll : execute matrixProgram (tc+4) s=some t := by
    rw [execute_add,ec,Option.bind_some,et]
  refine ⟨tc+4,t,eAll,by omega,hAt,hCounter,hRows,hOne,hCached,?_,?_,?_,?_,?_⟩
  · change ∀j,j< row+1 → ∀i,i< count →
      readComplex t.memory output (j*(count+1)+i)=_
    rw [hMemory]
    exact hEntries
  · change ∀j,j< row+1 → readComplex t.memory output (j*(count+1)+count)=_
    rw [hMemory]
    exact hTails
  · intro x hx
    change t.memory x=initial.memory x
    rw [hMemory]
    have hNext : output+(row+1)*(2*(count+1))=
      output+row*(2*(count+1))+2*(count+1) := by ring
    have hNew : x< output+row*(2*(count+1)) ∨
      output+row*(2*(count+1))+2*(count+1)≤ x := by omega
    have hOld : x< output ∨ output+row*(2*(count+1))≤ x := by omega
    exact (mc x hNew).trans (hInv.memoryFrame x hOld)
  · intro i hi
    change (Function.update t.indices 49705 (t.indices 49705+t.indices 49791)) i=
      initial.indices i
    rw [Function.update_of_ne (by omega : i≠49705)]
    exact (hIndex i hi).trans ((ic i hi).trans (hInv.indexFrame i hi))
  · intro i hi
    change t.registers i=initial.registers i
    exact (congrFun hReal i).trans ((rc i hi).trans (hInv.realFrame i hi))

end NLAOrdinaryMatrixAppendBody
