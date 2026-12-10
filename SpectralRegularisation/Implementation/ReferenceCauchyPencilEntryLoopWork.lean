module

public import SpectralRegularisation.Implementation.ReferenceCauchyPencilEntryMemoryWork

@[expose] public section

/-! The complete finite scatter loop. Prefix tables, source-word preservation and
sparse-write sets are local induction ghosts. -/
noncomputable section
set_option autoImplicit false
namespace NLAReferenceCauchyPencilEntry
open DeterministicSpectralRegularisation NLAPolynomialDegree

structure EntryData (N k row column values table : ℕ) (original : ℕ→ℝ)
    (originalIndices : ℕ→ℕ) (done : ℕ) (s : MachineState) : Prop where
  countArg : s.indices 43000=N
  sizeArg : s.indices 43001=k
  rowArg : s.indices 43002=row
  columnArg : s.indices 43003=column
  valuesArg : s.indices 43004=values
  tableArg : s.indices 43005=table
  one : s.indices 43008=1
  two : s.indices 43009=2
  counter : s.indices 43010=done
  realZero : s.registers 0=0
  diagonal : s.registers 2=diagonalWord row column
  completed : ∀ node,node<done → readComplex s.memory table (matrixEntryIndex k row column node)=
    (if row=column then 1 else 0)-readComplex original values node
  sourceWords : ∀ node,node<N → readComplex s.memory values node=readComplex original values node
  sparseFrame : ∀ address,(∀ node,node<done →
    address≠table+2*matrixEntryIndex k row column node ∧
    address≠table+2*matrixEntryIndex k row column node+1) → s.memory address=original address
  lowIndices : ∀ r,r<43007 → s.indices r=originalIndices r

theorem EntryData.pc_transfer {N k row column values table done : ℕ} {original : ℕ→ℝ}
    {indices : ℕ→ℕ} {s : MachineState}
    (h : EntryData N k row column values table original indices done s) (pc : ℕ) :
    EntryData N k row column values table original indices done {s with pc:=pc} := by
  exact ⟨h.countArg,h.sizeArg,h.rowArg,h.columnArg,h.valuesArg,h.tableArg,h.one,h.two,h.counter,
    h.realZero,h.diagonal,h.completed,h.sourceWords,h.sparseFrame,h.lowIndices⟩

theorem EntryData.next {N k row column values table done : ℕ} {original : ℕ→ℝ}
    {indices : ℕ→ℕ} {s : MachineState}
    (h : EntryData N k row column values table original indices done s)
    (hDone : done<N) (hRow : row<k) (hColumn : column<k)
    (hSeparate : values+2*N≤table ∨ table+2*N*k*k≤values) :
    EntryData N k row column values table original indices (done+1) (entryAdvanced s) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (entryBody_keeps_inputs s 43000 (by omega)).trans h.countArg
  · exact (entryBody_keeps_inputs s 43001 (by omega)).trans h.sizeArg
  · exact (entryBody_keeps_inputs s 43002 (by omega)).trans h.rowArg
  · exact (entryBody_keeps_inputs s 43003 (by omega)).trans h.columnArg
  · exact (entryBody_keeps_inputs s 43004 (by omega)).trans h.valuesArg
  · exact (entryBody_keeps_inputs s 43005 (by omega)).trans h.tableArg
  · exact (entryBody_keeps_inputs s 43008 (by omega)).trans h.one
  · exact (entryBody_keeps_inputs s 43009 (by omega)).trans h.two
  · rw [entryBody_counter,h.counter,h.one]
  · exact (entryBody_keeps_low_reals s 0 (by omega)).trans h.realZero
  · exact (entryBody_keeps_low_reals s 2 (by omega)).trans h.diagonal
  · intro node hNode
    by_cases hOld : node<done
    · exact (entryBody_keeps_node s k row column table done node h.sizeArg h.rowArg h.columnArg
        h.tableArg h.counter h.one h.two (by omega) (by omega)).trans (h.completed node hOld)
    · have hEq : node=done := by omega
      subst node
      have hv:=entryBody_node_value s k row column values table done h.sizeArg h.rowArg h.columnArg
        h.valuesArg h.tableArg h.counter h.one h.two h.realZero h.diagonal
      rw [h.sourceWords done hDone] at hv
      exact hv
  · intro node hNode
    exact (entryBody_keeps_source s N k row column values table done node h.sizeArg h.rowArg
      h.columnArg h.tableArg h.counter h.one h.two hDone hRow hColumn hNode hSeparate).trans
        (h.sourceWords node hNode)
  · intro address hNo
    have ht:=entryTargetAddress_eq s k row column table done h.sizeArg h.rowArg h.columnArg
      h.tableArg h.counter h.two
    have hCurrent:=hNo done (by omega)
    have hKeep : (entryAdvanced s).memory address=s.memory address := by
      apply entryBody_memory_frame
      · rw [ht];exact hCurrent.1
      · rw [ht,h.one];exact hCurrent.2
    exact hKeep.trans (h.sparseFrame address (fun node hn=>hNo node (by omega)))
  · intro r hr
    exact (entryBody_keeps_inputs s r (by omega)).trans (h.lowIndices r hr)

theorem entry_loop (N k row column values table : ℕ) (original : ℕ→ℝ) (indices : ℕ→ℕ)
    (done : ℕ) (s : MachineState) (hp : s.pc=11) (hBound : done≤N)
    (hRow : row<k) (hColumn : column<k)
    (hSeparate : values+2*N≤table ∨ table+2*N*k*k≤values)
    (h : EntryData N k row column values table original indices done s) :
    ∃ final,execute entryProgram (19*(N-done)+1) s=some final ∧ final.pc=30 ∧
      EntryData N k row column values table original indices N final := by
  have loop : ∀ remaining done,N=done+remaining → ∀ state : MachineState,
      state.pc=11 → EntryData N k row column values table original indices done state →
      ∃ final,execute entryProgram (19*remaining+1) state=some final ∧ final.pc=30 ∧
        EntryData N k row column values table original indices N final := by
    intro remaining
    induction remaining with
    | zero =>
      intro done hN state hpc hs
      have hEq : done=N := by omega
      refine ⟨{state with pc:=30},?_,rfl,?_⟩
      · simp [execute,step,entryProgram,hpc,hs.counter,hs.countArg,hEq]
      · simpa only [hEq] using hs.pc_transfer 30
    | succ remaining ih =>
      intro done hN state hpc hs
      have hDone : done<N := by omega
      let entry : MachineState:={state with pc:=12}
      have hd:=hs.pc_transfer 12
      have hGuard : execute entryProgram 1 state=some entry := by
        simp [execute,step,entryProgram,hpc,hs.counter,hs.countArg,hDone,entry]
      let next:=entryAdvanced entry
      have hn : EntryData N k row column values table original indices (done+1) next :=
        hd.next hDone hRow hColumn hSeparate
      have hPrefix : execute entryProgram 19 state=some next := by
        rw [show 19=1+18 from rfl,execute_add,hGuard,Option.bind_some]
        exact entryBody_execute entry rfl
      obtain ⟨final,he,hf,ht⟩:=ih (done+1) (by omega) next rfl hn
      refine ⟨final,?_,hf,ht⟩
      rw [show 19*(remaining+1)+1=19+(19*remaining+1) by omega,execute_add,hPrefix,Option.bind_some]
      exact he
  exact loop (N-done) done (by omega) s hp h

end NLAReferenceCauchyPencilEntry
