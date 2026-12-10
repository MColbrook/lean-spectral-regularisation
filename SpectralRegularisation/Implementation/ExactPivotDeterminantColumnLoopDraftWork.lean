module

public import SpectralRegularisation.Implementation.ExactPivotDeterminantRowPrefixDraftWork
public import SpectralRegularisation.Implementation.ExactPivotDeterminantInvariantDraftWork
public import SpectralRegularisation.Implementation.ExactPivotDeterminantPreservationDraftWork

@[expose] public section

/-! Full finite trailing-column execution. Partial matrices and snapshots are local
invariants derived from memory; the determinant root does not take them as ordinary runtime
inputs. -/
noncomputable section
set_option autoImplicit false
namespace NLAExactPivotDeterminantDraft
open DeterministicSpectralRegularisation

theorem updatedColumn_keeps_small_indices (s : MachineState) (r : ℕ) (hr : r < 42623) :
    (updatedColumn s).indices r=s.indices r := by
  simp [updatedColumn,columnAdvanced,storedEntry,subtractedEntry,loadedEntry,rowAddresses,rowAddressReady,
    show r ≠ 42623 by omega,show r ≠ 42630 by omega,show r ≠ 42631 by omega,
    show r ≠ 42632 by omega,show r ≠ 42633 by omega]

theorem updatedColumn_keeps_small_reals (s : MachineState) (r : ℕ) (hr : r < 14) :
    (updatedColumn s).registers r=s.registers r := by
  simp [updatedColumn,columnAdvanced,storedEntry,subtractedEntry,productRegisters,loadedEntry,
    show r ≠ 14 by omega,show r ≠ 15 by omega,show r ≠ 16 by omega,show r ≠ 17 by omega,
    show r ≠ 18 by omega,show r ≠ 19 by omega,show r ≠ 20 by omega]

theorem updatedColumn_counter (s : MachineState) :
    (updatedColumn s).indices 42623=s.indices 42623+s.indices 42601 := by
  simp [updatedColumn,columnAdvanced,storedEntry,subtractedEntry,loadedEntry,rowAddresses,rowAddressReady]

theorem cached_updatedColumn (k source arena : ℕ) (s : MachineState) (h : Cached k source arena s) :
    Cached k source arena (updatedColumn s) := by
  constructor
  · exact (updatedColumn_keeps_small_indices s 42600 (by omega)).trans h.zero
  · exact (updatedColumn_keeps_small_indices s 42601 (by omega)).trans h.one
  · exact (updatedColumn_keeps_small_indices s 42602 (by omega)).trans h.two
  · exact (updatedColumn_keeps_small_indices s 42603 (by omega)).trans h.order
  · exact (updatedColumn_keeps_small_indices s 42604 (by omega)).trans h.source
  · exact (updatedColumn_keeps_small_indices s 42605 (by omega)).trans h.arena
  · exact (updatedColumn_keeps_small_indices s 42606 (by omega)).trans h.entries
  · exact (updatedColumn_keeps_small_indices s 42607 (by omega)).trans h.words
  · exact (updatedColumn_keeps_small_reals s 0 (by omega)).trans h.realZero

structure ColumnData (k source arena : ℕ) (i j : Fin k) (factor : ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (original initialRegs : ℕ→ℝ) (ar ai : ℝ) (column : ℕ) (s : MachineState) : Prop where
  cached : Cached k source arena s
  pivot : s.indices 42620=j.val
  row : s.indices 42622=i.val
  counter : s.indices 42623=column
  factorWord : (⟨s.registers 12,s.registers 13⟩:ℂ)=factor
  matrix : sourceMatrix k arena s.memory=subtractPrefix A i j factor column
  outside : ∀ address,address < arena ∨ arena+2*k*k ≤ address → s.memory address=original address
  accumulatorReal : s.registers 2=ar
  accumulatorImag : s.registers 3=ai
  lowFrame : ∀ r,r < 14 → s.registers r=initialRegs r

theorem ColumnData.pc_transfer {k source arena : ℕ} {i j : Fin k} {factor : ℂ}
    {A : Matrix (Fin k) (Fin k) ℂ} {original initialRegs : ℕ→ℝ} {ar ai : ℝ} {column : ℕ}
    {s : MachineState} (h : ColumnData k source arena i j factor A original initialRegs ar ai column s) (pc : ℕ) :
    ColumnData k source arena i j factor A original initialRegs ar ai column {s with pc:=pc} := by
  rcases h with ⟨hc,hj,hi,ht,hf,hm,ho,har,hai,hLow⟩
  rcases hc with ⟨h0,h1,h2,hk,hs,ha,hn,hw,hz⟩
  exact ⟨⟨h0,h1,h2,hk,hs,ha,hn,hw,hz⟩,hj,hi,ht,hf,hm,ho,har,hai,hLow⟩

theorem ColumnData.next {k source arena : ℕ} {i j : Fin k} {factor : ℂ}
    {A : Matrix (Fin k) (Fin k) ℂ} {original initialRegs : ℕ→ℝ} {ar ai : ℝ} {column : ℕ}
    {s : MachineState} (h : ColumnData k source arena i j factor A original initialRegs ar ai column s)
    (hc : column < k) (hj : j.val ≤ column) (hij : i ≠ j) :
    ColumnData k source arena i j factor A original initialRegs ar ai (column+1) (updatedColumn s) := by
  refine ⟨cached_updatedColumn k source arena s h.cached,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (updatedColumn_keeps_small_indices s 42620 (by omega)).trans h.pivot
  · exact (updatedColumn_keeps_small_indices s 42622 (by omega)).trans h.row
  · rw [updatedColumn_counter,h.counter,h.cached.one]
  · simpa only [updatedColumn_keeps_small_reals s 12 (by omega),
      updatedColumn_keeps_small_reals s 13 (by omega)] using h.factorWord
  · let c : Fin k:=⟨column,hc⟩
    have he:=updatedColumn_matrix k arena i j c s h.cached.order h.row h.pivot h.counter
      h.cached.arena h.cached.one h.cached.two
    rw [h.matrix,h.factorWord] at he
    exact he.trans (subtractPrefix_next A i j c factor hij hj)
  · intro address ha
    exact (updatedColumn_outside k arena i ⟨column,hc⟩ s h.cached.order h.row h.counter
      h.cached.arena h.cached.one h.cached.two address ha).trans (h.outside address ha)
  · exact (updatedColumn_keeps_small_reals s 2 (by omega)).trans h.accumulatorReal
  · exact (updatedColumn_keeps_small_reals s 3 (by omega)).trans h.accumulatorImag
  · intro r hr
    exact (updatedColumn_keeps_small_reals s r hr).trans (h.lowFrame r hr)

theorem column_loop (k source arena : ℕ) (i j : Fin k) (factor : ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (original initialRegs : ℕ→ℝ) (ar ai : ℝ) (column : ℕ)
    (s : MachineState) (hp : s.pc=98) (hj : j.val ≤ column) (hc : column ≤ k) (hij : i ≠ j)
    (h : ColumnData k source arena i j factor A original initialRegs ar ai column s) :
    ∃ final,execute determinantProgram (27*(k-column)+1) s=some final ∧ final.pc=125 ∧
      ColumnData k source arena i j factor A original initialRegs ar ai k final := by
  have loop : ∀ remaining column,k=column+remaining → j.val ≤ column → ∀ state : MachineState,
      state.pc=98 → ColumnData k source arena i j factor A original initialRegs ar ai column state →
      ∃ final,execute determinantProgram (27*remaining+1) state=some final ∧ final.pc=125 ∧
        ColumnData k source arena i j factor A original initialRegs ar ai k final := by
    intro remaining
    induction remaining with
    | zero =>
      intro column hk _ state hpc hs
      have heq : column=k := by omega
      refine ⟨{state with pc:=125},?_,rfl,?_⟩
      · simp [execute,step,determinantProgram,hpc,hs.counter,hs.cached.order,heq]
      · simpa only [heq] using hs.pc_transfer 125
    | succ remaining ih =>
      intro column hk hj state hpc hs
      have hc : column < k := by omega
      let entry : MachineState:={state with pc:=99}
      have hEntry : ColumnData k source arena i j factor A original initialRegs ar ai column entry := hs.pc_transfer 99
      have hGuard : execute determinantProgram 1 state=some entry := by
        simp [execute,step,determinantProgram,hpc,hs.counter,hs.cached.order,hc,entry]
      let next:=updatedColumn entry
      have hn : ColumnData k source arena i j factor A original initialRegs ar ai (column+1) next :=
        hEntry.next hc hj hij
      have hPrefix : execute determinantProgram 27 state=some next := by
        rw [show 27=1+26 from rfl,execute_add,hGuard,Option.bind_some]
        exact updatedColumn_execute entry rfl
      obtain ⟨final,he,hf,hd⟩:=ih (column+1) (by omega) (by omega) next rfl hn
      refine ⟨final,?_,hf,hd⟩
      rw [show 27*(remaining+1)+1=27+(27*remaining+1) by omega,execute_add,hPrefix,Option.bind_some]
      exact he
  exact loop (k-column) column (by omega) hj s hp h

theorem row_columns_correct (k source arena : ℕ) (i j : Fin k) (s : MachineState)
    (hp : s.pc=98) (hc : Cached k source arena s) (hi : s.indices 42622=i.val)
    (hj : s.indices 42620=j.val) (hColumn : s.indices 42623=j.val) (hji : j.val < i.val)
    (hUpper : PartialUpper j.val (sourceMatrix k arena s.memory)) :
    ∃ final,execute determinantProgram (27*(k-j.val)+1) s=some final ∧ final.pc=125 ∧
      sourceMatrix k arena final.memory=subtractRow (sourceMatrix k arena s.memory) i j
        (⟨s.registers 12,s.registers 13⟩:ℂ) ∧
      (sourceMatrix k arena final.memory).det=(sourceMatrix k arena s.memory).det ∧
      Cached k source arena final ∧ final.indices 42622=i.val ∧ final.indices 42620=j.val ∧
      final.registers 2=s.registers 2 ∧ final.registers 3=s.registers 3 ∧
      (∀ address,address < arena ∨ arena+2*k*k ≤ address → final.memory address=s.memory address) ∧
      (∀ r,r < 14 → final.registers r=s.registers r) := by
  let A:=sourceMatrix k arena s.memory
  let factor : ℂ:=⟨s.registers 12,s.registers 13⟩
  have hij : i ≠ j := by intro heq;subst i;omega
  have hData : ColumnData k source arena i j factor A s.memory s.registers (s.registers 2) (s.registers 3) j.val s := by
    refine ⟨hc,hj,hi,hColumn,rfl,?_,?_,rfl,rfl,?_⟩
    · exact (subtractPrefix_initial A i j factor).symm
    · intro address _;rfl
    · intro r _;rfl
  obtain ⟨final,he,hf,hd⟩:=column_loop k source arena i j factor A s.memory s.registers
    (s.registers 2) (s.registers 3) j.val s hp le_rfl (by omega) hij hData
  have hm := hd.matrix.trans (subtractPrefix_complete A i j factor hji hUpper)
  refine ⟨final,he,hf,hm,?_,hd.cached,hd.row,hd.pivot,hd.accumulatorReal,hd.accumulatorImag,hd.outside,hd.lowFrame⟩
  rw [hm,subtractRow_det A i j hij factor]

end NLAExactPivotDeterminantDraft
