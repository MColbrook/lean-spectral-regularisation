module

public import SpectralRegularisation.Implementation.OrdinaryMatrixAppendBodyWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLAOrdinaryMatrixAppendLoop
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree
open NLAOrdinaryMatrixAppendProgram NLAOrdinaryMatrixAppendInvariant
open NLAOrdinaryMatrixAppendControl NLAOrdinaryMatrixAppendSetup NLAOrdinaryMatrixAppendBody

def matrixClock (rows count : ℕ) : ℕ := rows*(19*(count+1)+100)+30

theorem matrixClock_le_linear (rows count : ℕ) :
    matrixClock rows count≤200*(rows+1)*(count+1) := by
  have hP : 1≤ count+1 := by omega
  have hR:=Nat.mul_le_mul_left rows hP
  unfold matrixClock
  nlinarith only [hP,hR]

theorem loop_execute (rows count source tail output : ℕ) (initial s : MachineState)
    (hSource : source+rows*(2*count)≤ output) (hTail : tail+2*rows≤ output)
    (hp : s.pc=address 1) (hInv : Invariant rows count source tail output initial 0 s) :
    ∃ticks t,execute matrixProgram ticks s=some t ∧ t.pc=address 6 ∧
      Invariant rows count source tail output initial rows t ∧
      ticks≤ rows*(19*(count+1)+92)+1 := by
  let Inv:=Invariant rows count source tail output initial
  have hBody : ∀(row : ℕ)(u : MachineState),row< rows → u.pc=address 1 →
      u.indices 49705=row → u.indices 49700=rows → u.indices 49791=1 → Inv row u →
      ∃ticks v,execute matrixProgram ticks {u with pc:=address 2}=some v ∧
        ticks≤19*(count+1)+90 ∧
        matrixProgram[v.pc]?=some (.indexAdd 49705 49705 49791 (address 1)) ∧
        v.indices 49705=row ∧ v.indices 49700=rows ∧ v.indices 49791=1 ∧
        Inv (row+1) (countedLoopBump v 49705 49791 (address 1)) := by
    intro row u hr _ _ _ _ hi
    exact body_execute rows count source tail output row initial {u with pc:=address 2}
      hr hSource hTail rfl
        (invariant_pc rows count source tail output row (address 2) initial u hi)
  obtain ⟨ticks,t,he,pt,_row,_rows,_one,hFinal,ht⟩:=
    countedLoop_execution_at matrixProgram 49705 49700 49791
      (address 1) (address 2) (address 6) rows (19*(count+1)+90)
        (by decide) (by decide) guard_instruction Inv hBody rows 0 s (by omega)
        hp hInv.cached.counter_eq hInv.cached.rows_eq hInv.cached.one_eq hInv
  have hi : Invariant rows count source tail output initial rows t :=
    ⟨cached_transfer rows count source tail output rows {t with pc:=address 1} t
      hFinal.cached (fun _ _=>rfl),hFinal.entries,hFinal.tails,
        hFinal.memoryFrame,hFinal.indexFrame,hFinal.realFrame⟩
  exact ⟨ticks,t,he,pt,hi,by simpa only [Nat.add_assoc] using ht⟩

theorem matrixProgram_correct (rows count source tail output : ℕ) (s : MachineState)
    (hp : s.pc=0) (hr : s.indices 49600=rows) (hc : s.indices 49601=count)
    (hs : s.indices 49602=source) (ht : s.indices 49603=tail)
    (ho : s.indices 49604=output)
    (hSource : source+rows*(2*count)≤ output) (hTail : tail+2*rows≤ output) :
    ∃ticks final,execute matrixProgram ticks s=some final ∧ Halted matrixProgram final ∧
      ticks≤ matrixClock rows count ∧ final.indices 0=rows ∧ final.indices 1=count+1 ∧
      final.indices 15=output ∧ final.indices 16=output+rows*(2*(count+1)) ∧
      final.indices 17=output+rows*(2*(count+1)) ∧
      (∀row,row< rows → ∀i,i< count → readComplex final.memory output (row*(count+1)+i)=
        readComplex s.memory source (row*count+i)) ∧
      (∀row,row< rows → readComplex final.memory output (row*(count+1)+count)=
        readComplex s.memory tail row) ∧
      (∀x,x< output ∨ output+rows*(2*(count+1))≤ x → final.memory x=s.memory x) ∧
      (∀i,49800≤ i → final.indices i=s.indices i) ∧
      (∀i,32≤ i → final.registers i=s.registers i) := by
  obtain ⟨ready,er,pr,ir⟩:=setup_execute rows count source tail output s hp hr hc hs ht ho
  obtain ⟨tl,u,el,pu,iu,cl⟩:=loop_execute rows count source tail output
    s ready hSource hTail pr ir
  let v:=run returnAssignments {u with pc:=0}
  obtain ⟨ev,hv,_⟩:=program_correct returnAssignments {u with pc:=0} rfl
  have eReturn:=execute_call 6 7 (program returnAssignments) (by decide) rfl
    u v pu returnAssignments.length ev hv
  have eReturnSix : execute matrixProgram 6 u=some (callResult 6 7 v) := by
    simpa [returnAssignments] using eReturn
  have eAll : execute matrixProgram (16+tl+6) s=some (callResult 6 7 v) := by
    rw [execute_add,execute_add,er,Option.bind_some,el,Option.bind_some,eReturnSix]
  have hMemory : (callResult 6 7 v).memory=u.memory :=
    run_memory returnAssignments {u with pc:=0}
  obtain ⟨v0,v1,v15,v16,v17⟩:=return_ready rows count source tail output rows
    {u with pc:=0}
      (cached_transfer rows count source tail output rows u _ iu.cached (fun _ _=>rfl))
  refine ⟨16+tl+6,callResult 6 7 v,eAll,program_halted _ rfl,?_,
    v0,v1,v15,v16,v17,?_,?_,?_,?_,?_⟩
  · have hm:=Nat.mul_le_mul_left rows
      (show 19*(count+1)+92≤19*(count+1)+100 by omega)
    unfold matrixClock
    omega
  · rw [hMemory]
    exact iu.entries
  · rw [hMemory]
    exact iu.tails
  · intro x hx
    exact (congrFun hMemory x).trans (iu.memoryFrame x hx)
  · intro i hi
    exact (assignments_high returnAssignments (Or.inr (Or.inr (Or.inr rfl)))
      {u with pc:=0} i hi).trans (iu.indexFrame i hi)
  · intro i hi
    exact (congrFun (run_reals returnAssignments {u with pc:=0}) i).trans (iu.realFrame i hi)

end NLAOrdinaryMatrixAppendLoop
