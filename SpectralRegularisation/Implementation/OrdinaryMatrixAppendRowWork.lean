module

public import SpectralRegularisation.Implementation.OrdinaryMatrixAppendControlWork
public import SpectralRegularisation.Implementation.OrdinaryRowAppendRootWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAOrdinaryMatrixAppendRow
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree
open NLAOrdinaryMatrixAppendProgram NLAOrdinaryMatrixAppendInvariant
open NLAOrdinaryMatrixAppendControl

theorem row_execute (rows count source tail output row : ℕ) (hr : row< rows)
    (s : MachineState) (hp : s.pc=address 2)
    (h : Cached rows count source tail output row s)
    (hSource : source+rows*(2*count)≤ output) (hTail : tail+2*rows≤ output) :
    ∃ticks final,execute matrixProgram ticks s=some final ∧ final.pc=address 4 ∧
      ticks≤19*(count+1)+86 ∧ Cached rows count source tail output row final ∧
      (∀i,i< count → readComplex final.memory (output+row*(2*(count+1))) i=
        readComplex s.memory (source+row*(2*count)) i) ∧
      readComplex final.memory (output+row*(2*(count+1))) count=
        readComplex s.memory (tail+2*row) 0 ∧
      (∀x,x< output+row*(2*(count+1)) ∨
        output+row*(2*(count+1))+2*(count+1)≤ x → final.memory x=s.memory x) ∧
      (∀i,49800≤ i → final.indices i=s.indices i) ∧
      (∀i,32≤ i → final.registers i=s.registers i) := by
  let zero : MachineState:={s with pc:=0}
  have hZero : Cached rows count source tail output row zero :=
    cached_transfer rows count source tail output row s zero h (fun _ _=>rfl)
  let raw:=run rowAssignments zero
  obtain ⟨eRaw,hRaw,_⟩:=program_correct rowAssignments zero rfl
  let args:=callResult 2 3 raw
  have eNI : execute matrixProgram 5 s=some args := by
    simpa [rowAssignments] using execute_call 2 3 (program rowAssignments)
      (by decide) rfl s raw hp rowAssignments.length eRaw hRaw
  have hcRaw:=row_cached rows count source tail output row zero hZero
  have hcArgs : Cached rows count source tail output row args :=
    cached_transfer rows count source tail output row raw args hcRaw (fun _ _=>rfl)
  obtain ⟨h0,h1,h2,h3⟩:=row_ready rows count source tail output row zero hZero
  let start : MachineState:={args with pc:=0}
  have hsRow:=source_row_before_output rows count source output row hr hSource
  have htRow:=tail_row_before_output rows tail output row hr hTail
  have hOut : output≤ output+row*(2*(count+1)) := Nat.le_add_right _ _
  obtain ⟨tk,w,hw⟩:=NLAOrdinaryRowAppendRoot.appendProgram_correct
    count (source+row*(2*count)) (tail+2*row) (output+row*(2*(count+1)))
    start rfl h0 h1 h2 h3 (by omega) (by omega)
  let final:=callResult 3 4 w
  have eKernel : execute matrixProgram (tk+1) args=some final :=
    execute_call 3 4 (NLAOrdinaryRowAppendProgram.appendProgram 0)
      (by decide) rfl args w rfl tk hw.execution hw.halted
  have hwCache : Cached rows count source tail output row w :=
    cached_transfer rows count source tail output row args w hcArgs
      (fun i hi=>hw.indices i (by omega))
  have hfCache : Cached rows count source tail output row final :=
    cached_transfer rows count source tail output row w final hwCache (fun _ _=>rfl)
  have hm : start.memory=s.memory := run_memory rowAssignments zero
  have hrm : start.registers=s.registers := run_reals rowAssignments zero
  refine ⟨5+(tk+1),final,?_,rfl,by have hc:=hw.clock;omega,hfCache,?_,?_,?_,?_,?_⟩
  · rw [execute_add,eNI,Option.bind_some,eKernel]
  · intro i hi
    have hVal:=hw.entries i hi
    exact hVal.trans (by rw [hm])
  · exact hw.last.trans (by rw [hm])
  · intro x hx
    exact (hw.memory x hx).trans (congrFun hm x)
  · intro i hi
    exact (hw.indices i (by omega)).trans
      (assignments_high rowAssignments (Or.inr (Or.inl rfl)) zero i hi)
  · intro i hi
    exact (hw.reals i hi).trans (congrFun hrm i)

end NLAOrdinaryMatrixAppendRow
