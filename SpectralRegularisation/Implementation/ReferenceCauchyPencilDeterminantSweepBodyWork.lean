module

public import SpectralRegularisation.Implementation.ReferenceCauchyPencilDeterminantSweepDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAReferenceCauchyPencilDeterminantSweep
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree

def nodePrepared (s : MachineState) : MachineState :=
  callResult 2 3 (run nodeAssignments {s with pc:=0})

def advanced (s : MachineState) : MachineState :=
  {s with pc:=address 1,indices:=Function.update s.indices 43406 (s.indices 43406+s.indices 43408)}

theorem nodePrepared_execute (s : MachineState) (hp : s.pc=address 2) :
    execute sweepProgram 8 s=some (nodePrepared s) := by
  have h:=program_correct nodeAssignments {s with pc:=0} rfl
  exact execute_call 2 3 (program nodeAssignments) (by decide) rfl s _ hp 7 h.1 h.2.1

theorem nodePrepared_memory (s : MachineState) : (nodePrepared s).memory=s.memory :=
  run_memory nodeAssignments {s with pc:=0}

theorem nodePrepared_reals (s : MachineState) : (nodePrepared s).registers=s.registers :=
  run_reals nodeAssignments {s with pc:=0}

theorem nodePrepared_keeps (s : MachineState) (i : ℕ)
    (h : i≠43200 ∧ i≠43201 ∧ i≠43202 ∧ i≠43203 ∧ i≠43204 ∧ i≠43411 ∧ i≠43412) :
    (nodePrepared s).indices i=s.indices i := by
  simp only [nodePrepared,callResult,relocateState,NLAToomDFSController.jumpState]
  apply run_index_outside
  simp [nodeAssignments,destination,h]

theorem nodePrepared_values {N k table p0 output arena done : ℕ} {original s : MachineState}
    (h : SweepData N k table p0 output arena done original s) :
    (nodePrepared s).indices 43200=k ∧
    (nodePrepared s).indices 43201=nodeSource k table done ∧
    (nodePrepared s).indices 43202=arena ∧
    (nodePrepared s).indices 43203=p0+2*done ∧
    (nodePrepared s).indices 43204=output+2*done := by
  simp [nodePrepared,callResult,relocateState,NLAToomDFSController.jumpState,nodeAssignments,
    run,applyAssignment,destination,value,h.order,h.counter,h.zero,h.tableArg,h.arenaArg,
    h.stride,h.valuesArg,h.two,h.outputArg,nodeSource,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

theorem advance_execute (s : MachineState) (hp : s.pc=address 4) :
    execute sweepProgram 1 s=some (advanced s) := by
  simp [execute,step,advance_fetch s hp,advanced]

theorem one_iteration (N k table p0 output arena done : ℕ) (original s : MachineState)
    (hp : s.pc=address 1) (hDone : done<N)
    (hTable : table+2*(N*k*k)≤output) (hP0 : p0+2*N≤output) (hBefore : output+2*N≤arena)
    (h : SweepData N k table p0 output arena done original s) :
    ∃ ticks next,execute sweepProgram ticks s=some next ∧ next.pc=address 1 ∧
      ticks≤NLAExactPivotDeterminantDraft.clock k+31 ∧
      SweepData N k table p0 output arena (done+1) original next := by
  let entry : MachineState:={s with pc:=address 2}
  have he:=h.pc_transfer (address 2)
  have hGuard : execute sweepProgram 1 s=some entry := by
    simp [execute,step,guard_fetch s hp,h.counter,h.count,hDone,entry]
  let a:=nodePrepared entry
  have hA : execute sweepProgram 8 entry=some a:=nodePrepared_execute entry rfl
  obtain ⟨aK,aS,aB,aP,aO⟩:=nodePrepared_values he
  obtain ⟨tc,raw,hCall,hHalt,hClock,hValue,hMemory,hIndices,hReals⟩:=
    NLAReferenceCauchyPencilDeterminantNode.nodeProgram_correct k (nodeSource k table done) arena
      (p0+2*done) (output+2*done) {a with pc:=0} rfl aK aS aB aP aO
      ((node_source_end N k table output done hDone hTable).trans (by omega)) (by omega) (by omega)
  let b:=callResult 3 4 raw
  have hB : execute sweepProgram (tc+1) a=some b:=execute_call 3 4
    NLAReferenceCauchyPencilDeterminantNode.nodeProgram (by decide) rfl a raw rfl tc hCall hHalt
  let next:=advanced b
  have hNextMemory : next.memory=raw.memory := by
    dsimp only [next,advanced,b,callResult,relocateState,NLAToomDFSController.jumpState]
  have hNextReals : next.registers=raw.registers := by
    dsimp only [next,advanced,b,callResult,relocateState,NLAToomDFSController.jumpState]
  have hNext : execute sweepProgram 1 b=some next:=advance_execute b rfl
  have hCache (i : ℕ) (hLow : 43400≤ i) (hHigh : i≤43410) : b.indices i=s.indices i := by
    exact (hIndices i (by omega)).trans (nodePrepared_keeps entry i (by omega))
  have hNextCache (i : ℕ) (hLow : 43400≤ i) (hHigh : i≤43410) (hNe : i≠43406) :
      next.indices i=s.indices i := by
    exact (show next.indices i=b.indices i by simp [next,advanced,hNe]).trans (hCache i hLow hHigh)
  have hFrame (x : ℕ) (hx : x<output+2*done ∨ output+2*done+2≤x)
      (ha : x<arena ∨ arena+2*k*k≤x) : next.memory x=s.memory x := by
    rw [hNextMemory]
    exact (hMemory x hx ha).trans (congrFun (nodePrepared_memory entry) x)
  have hPrefix (x : ℕ) (hx : x<output) : s.memory x=original.memory x:=
    h.memory x (Or.inl hx) (Or.inl (by omega))
  have hMatrixSnap : NLAExactPivotDeterminantDraft.sourceMatrix k (nodeSource k table done) s.memory=
      NLAExactPivotDeterminantDraft.sourceMatrix k (nodeSource k table done) original.memory :=
    sourceMatrix_prefix k (nodeSource k table done) output original.memory s.memory
      (node_source_end N k table output done hDone hTable) hPrefix
  have hP0Snap : readComplex s.memory p0 done=readComplex original.memory p0 done := by
    simp only [readComplex]
    rw [hPrefix _ (by omega),hPrefix _ (by omega)]
  have hNew : readComplex next.memory output done=nodeValue k table p0 done original.memory := by
    have hAMemory : a.memory=s.memory := nodePrepared_memory entry
    have hv0 : readComplex raw.memory (output+2*done) 0=
        (NLAExactPivotDeterminantDraft.sourceMatrix k (nodeSource k table done) a.memory).det*
          readComplex a.memory (p0+2*done) 0 := hValue
    rw [hAMemory] at hv0
    have hv : readComplex next.memory (output+2*done) 0=
        (NLAExactPivotDeterminantDraft.sourceMatrix k (nodeSource k table done) s.memory).det*
          readComplex s.memory (p0+2*done) 0 := by
      rw [hNextMemory]
      exact hv0
    rw [readComplex_shift,readComplex_shift,hMatrixSnap,hP0Snap] at hv
    exact hv
  refine ⟨1+8+(tc+1)+1,next,?_,rfl,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [execute_add,execute_add,execute_add,hGuard,Option.bind_some,hA,Option.bind_some,hB,Option.bind_some]
    exact hNext
  · exact (hNextCache _ (by decide) (by decide) (by decide)).trans h.count
  · exact (hNextCache _ (by decide) (by decide) (by decide)).trans h.order
  · exact (hNextCache _ (by decide) (by decide) (by decide)).trans h.tableArg
  · exact (hNextCache _ (by decide) (by decide) (by decide)).trans h.valuesArg
  · exact (hNextCache _ (by decide) (by decide) (by decide)).trans h.outputArg
  · exact (hNextCache _ (by decide) (by decide) (by decide)).trans h.arenaArg
  · change b.indices 43406+b.indices 43408=done+1
    rw [hCache _ (by decide) (by decide),hCache _ (by decide) (by decide),h.counter,h.one]
  · exact (hNextCache _ (by decide) (by decide) (by decide)).trans h.zero
  · exact (hNextCache _ (by decide) (by decide) (by decide)).trans h.one
  · exact (hNextCache _ (by decide) (by decide) (by decide)).trans h.two
  · exact (hNextCache _ (by decide) (by decide) (by decide)).trans h.stride
  · intro j hj
    by_cases hOld : j<done
    · have hRead : readComplex next.memory output j=readComplex s.memory output j := by
        simp only [readComplex]
        rw [hFrame _ (Or.inl (by omega)) (Or.inl (by omega)),
          hFrame _ (Or.inl (by omega)) (Or.inl (by omega))]
      exact hRead.trans (h.completed j hOld)
    · have hjEq : j=done:=by omega
      simpa only [hjEq] using hNew
  · intro x hx ha
    have hc : x<output+2*done ∨ output+2*done+2≤x := by
      rcases hx with hx|hx
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    exact (hFrame x hc ha).trans (h.memory x hx ha)
  · intro i hi
    have hNi : next.indices i=b.indices i:=by simp [next,advanced,show i≠43406 by omega]
    exact hNi.trans ((hIndices i (by omega)).trans ((nodePrepared_keeps entry i (by omega)).trans (h.indices i hi)))
  · intro i hi
    rw [hNextReals]
    exact (hReals i hi).trans ((congrFun (nodePrepared_reals entry) i).trans (h.reals i hi))

end NLAReferenceCauchyPencilDeterminantSweep
