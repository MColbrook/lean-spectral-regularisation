module


public import SpectralRegularisation.Implementation.StridedRowCopyExecutionWork

@[expose] public section

noncomputable section
namespace NLARootAssemblyStridedFrame
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAStridedRowCopyProgram
  NLAStridedRowCopyData NLAStridedRowCopyControl NLAStridedRowCopyCopy NLAStridedRowCopyBody

/- The instruction traces and the base row induction are reused from
StridedRowCopyBodyWork and StridedRowCopyExecutionWork. The strengthened frame
preserves words between physically written row segments, including other columns. -/
theorem body_precise (rows cols sourceStride destinationStride source output row : ℕ)
    (initial s : MachineState) (hr : row < rows) (hS : cols ≤ sourceStride) (hD : cols ≤ destinationStride)
    (hSeparate : source+rows*(2*sourceStride) ≤ output ∨ output+rows*(2*destinationStride) ≤ source)
    (hpc : s.pc=address 2) (hInv : Invariant rows cols sourceStride destinationStride source output initial row s) :
    ∃ ticks t, execute rowCopyProgram ticks s=some t ∧ ticks ≤ 12*cols+14 ∧
      rowCopyProgram[t.pc]?=some (.indexAdd 13206 13206 13210 (address 1)) ∧
      t.indices 13206=row ∧ t.indices 13200=rows ∧ t.indices 13210=1 ∧
      Invariant rows cols sourceStride destinationStride source output initial (row+1)
        (countedLoopBump t 13206 13210 (address 1)) ∧
      (∀ z, z<output+row*(2*destinationStride) ∨ output+row*(2*destinationStride)+2*cols≤z → t.memory z=s.memory z) := by
  obtain ⟨tc,copied,hec,hpcopy,htc,hcc,hWords,hCopyMem,hCopyIdx,hCopyReal⟩ :=
    copy_execute rows cols sourceStride destinationStride source output row s hr hS hD hSeparate hpc hInv.cached
  have hSourceEnd := row_end_le rows sourceStride cols row hr hS
  have hDestinationEnd := row_end_le rows destinationStride cols row hr hD
  have hAll : Copied initial.memory copied.memory sourceStride destinationStride source output (row+1) cols := by
    intro j hj z hz
    by_cases hPrev : j < row
    · have hBefore := row_end_le row destinationStride cols j hPrev hD
      have hOutside : output+j*(2*destinationStride)+z < output+row*(2*destinationStride) := by omega
      exact (hCopyMem _ (Or.inl hOutside)).trans (hInv.copied j hPrev z hz)
    · have heq : j=row := by omega
      subst j
      have hSourceOutside : source+row*(2*sourceStride)+z < output ∨
          output+rows*(2*destinationStride) ≤ source+row*(2*sourceStride)+z := by
        rcases hSeparate with h|h
        · left;omega
        · right;omega
      exact (hWords z hz).trans (hInv.memoryFrame _ hSourceOutside)
  obtain ⟨t,hea,hAt,hCounter,hRows,hOne,hCached,hMemory,hReal,hIndex⟩ :=
    advance_execute rows cols sourceStride destinationStride source output row copied hpcopy hcc
  have hExec : execute rowCopyProgram (tc+3) s=some t := by
    rw [execute_add,hec,Option.bind_some]
    exact hea
  refine ⟨tc+3,t,hExec,by omega,hAt,hCounter,hRows,hOne,⟨hCached,?_,?_,?_,?_⟩,?_⟩
  · change Copied initial.memory t.memory sourceStride destinationStride source output (row+1) cols
    rw [hMemory]
    exact hAll
  · intro z hz
    change t.memory z=initial.memory z
    rw [hMemory]
    have hOutside : z < output+row*(2*destinationStride) ∨ output+row*(2*destinationStride)+2*cols ≤ z := by
      rcases hz with hz|hz
      · left;omega
      · right;omega
    exact (hCopyMem z hOutside).trans (hInv.memoryFrame z hz)
  · intro i hi
    change (Function.update t.indices 13206 (t.indices 13206+t.indices 13210)) i=initial.indices i
    rw [Function.update_of_ne (by omega : i≠13206)]
    exact (hIndex i hi).trans ((hCopyIdx i hi).trans (hInv.indexFrame i hi))
  · intro i hi
    change t.registers i=initial.registers i
    exact (congrFun hReal i).trans ((hCopyReal i hi).trans (hInv.realFrame i hi))
  · intro z hz
    rw [hMemory];exact hCopyMem z hz


def Outside (rows cols stride output z : ℕ) : Prop :=
  ∀ i, i<rows → z<output+i*(2*stride) ∨ output+i*(2*stride)+2*cols≤z

theorem loop_precise (rows cols ss ds source output : ℕ)
    (initial s : MachineState) (hS : cols ≤ ss) (hD : cols ≤ ds)
    (hSep : source+rows*(2*ss) ≤ output ∨ output+rows*(2*ds) ≤ source)
    (pc : s.pc=address 1) (hi : Invariant rows cols ss ds source output initial 0 s)
    (sm : s.memory=initial.memory) :
    ∃ t o,execute rowCopyProgram t s=some o ∧ o.pc=address 6 ∧
      Invariant rows cols ss ds source output initial rows o ∧
      (∀ z,Outside rows cols ds output z → o.memory z=initial.memory z) ∧
      t≤rows*(12*cols+16)+1 := by
  let Inv := fun r (m : MachineState) => Invariant rows cols ss ds source output initial r m ∧
    (∀ z,Outside rows cols ds output z → m.memory z=initial.memory z)
  have run : ∀ (r : ℕ) (u : MachineState), r<rows → u.pc=address 1 →
      u.indices 13206=r → u.indices 13200=rows → u.indices 13210=1 → Inv r u →
      ∃ (t : ℕ) (v : MachineState), execute rowCopyProgram t {u with pc:=address 2}=some v ∧
        t≤12*cols+14 ∧ rowCopyProgram[v.pc]?=some (.indexAdd 13206 13206 13210 (address 1)) ∧
        v.indices 13206=r ∧ v.indices 13200=rows ∧ v.indices 13210=1 ∧
        Inv (r+1) (countedLoopBump v 13206 13210 (address 1)) := by
    intro r u hr _ _ _ _ h
    obtain ⟨t,v,ex,ht,hit,cc,rr,one,ih,fr⟩:=body_precise rows cols ss ds source output r initial {u with pc:=address 2} hr hS hD hSep rfl (invariant_pc _ _ _ _ _ _ _ _ initial u h.1)
    exact ⟨t,v,ex,ht,hit,cc,rr,one,ih,fun z hz=>(fr z (hz r hr)).trans (h.2 z hz)⟩
  have first : Inv 0 s := ⟨hi,fun z _=>congrFun sm z⟩
  obtain ⟨t,v,he,hp,_,_,_,hf,cost⟩ := countedLoop_execution_at rowCopyProgram 13206 13200 13210 (address 1) (address 2) (address 6)
      rows (12*cols+14) (by decide) (by decide) guard_instruction Inv run rows 0 s (by omega)
      pc hi.cached.counter_eq hi.cached.rows_eq hi.cached.one_eq first
  have f:=hf.1
  have hI : Invariant rows cols ss ds source output initial rows v := by
    refine ⟨?_,f.copied,f.memoryFrame,f.indexFrame,f.realFrame⟩
    exact cached_transfer rows cols ss ds source output rows {v with pc:=address 1} v f.cached (fun _ _=>rfl)
  exact ⟨t,v,he,hp,hI,hf.2,by simpa only [Nat.add_assoc] using cost⟩

theorem exact_copy (rows cols ss ds source output : ℕ)
    (s : MachineState) (hpc : s.pc=0) (hR : s.indices 0=rows) (hC : s.indices 1=cols)
    (hS : s.indices 2=ss) (hD : s.indices 3=ds) (hSource : s.indices 15=source) (hOutput : s.indices 16=output)
    (sw : cols≤ss) (dw : cols≤ds) (sep : source+rows*(2*ss)≤output ∨ output+rows*(2*ds)≤source) :
    ∃ t o,execute rowCopyProgram t s=some o ∧ Halted rowCopyProgram o ∧ t≤rows*(12*cols+16)+25 ∧
      Copied s.memory o.memory ss ds source output rows cols ∧
      (∀ a,Outside rows cols ds output a → o.memory a=s.memory a) ∧
      (∀ i : ℕ, 13300 ≤ i → o.indices i=s.indices i) ∧
      (∀ i : ℕ, 32 ≤ i → o.registers i=s.registers i) := by
  obtain ⟨m,em,pc,hm⟩:=setup_execute rows cols ss ds source output s hpc hR hC hS hD hSource hOutput
  let u:=run setupAssignments {s with pc:=0}
  have start:=program_correct setupAssignments {s with pc:=0} rfl
  have ex:=execute_call 0 1 (program setupAssignments) (by decide) rfl s u (by simpa [address] using hpc) setupAssignments.length start.1 start.2.1
  have eq : m=callResult 0 1 u := Option.some.inj (em.symm.trans ex)
  have sm : m.memory=s.memory := by rw [eq];exact run_memory setupAssignments {s with pc:=0}
  obtain ⟨t,v,ev,hpv,hv,fr,cost⟩:=loop_precise rows cols ss ds source output s m sw dw sep pc hm sm
  let w:=run returnAssignments {v with pc:=0}
  have ret:=program_correct returnAssignments {v with pc:=0} rfl
  have er:=execute_call 6 7 (program returnAssignments) (by decide) rfl v w hpv returnAssignments.length ret.1 ret.2.1
  have e5 : execute rowCopyProgram 5 v=some (callResult 6 7 w) := by simpa [returnAssignments] using er
  have hExec : execute rowCopyProgram (19+t+5) s=some (callResult 6 7 w) := by
    rw [execute_add,execute_add,em,Option.bind_some,ev,Option.bind_some];exact e5
  have memory : (callResult 6 7 w).memory=v.memory := run_memory returnAssignments {v with pc:=0}
  refine ⟨_,_,hExec,program_halted _ rfl,by omega,?_,?_,(execute_frames _ s _ hExec).1,(execute_frames _ s _ hExec).2⟩
  · rw [memory];exact hv.copied
  · intro a ha;exact (congrFun memory a).trans (fr a ha)

end NLARootAssemblyStridedFrame
end
