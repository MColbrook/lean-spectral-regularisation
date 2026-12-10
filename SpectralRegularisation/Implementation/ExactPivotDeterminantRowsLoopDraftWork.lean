module

public import SpectralRegularisation.Implementation.ExactPivotDeterminantRowStepDraftWork

@[expose] public section

/-! Finite all-lower-rows loop. Every factor is recomputed from actual current matrix words.
Cached matrices/cleared columns are local induction ghosts, not inputs to the ordinary
determinant root. -/
noncomputable section
set_option autoImplicit false
namespace NLAExactPivotDeterminantDraft
open DeterministicSpectralRegularisation

def rowTicks (k j : ℕ) : ℕ := 27*(k-j)+20

structure RowsData (k source arena : ℕ) (j : Fin k)
    (originalMatrix : Matrix (Fin k) (Fin k) ℂ) (originalMemory initialRegs : ℕ→ℝ)
    (row : ℕ) (s : MachineState) : Prop where
  cached : Cached k source arena s
  pivot : s.indices 42620=j.val
  rowCounter : s.indices 42622=row
  upper : PartialUpper j.val (sourceMatrix k arena s.memory)
  determinant : (sourceMatrix k arena s.memory).det=originalMatrix.det
  cleared : ∀ i : Fin k,j.val < i.val → i.val < row → sourceMatrix k arena s.memory i j=0
  retained : ∀ i : Fin k,i.val ≤ j.val → sourceMatrix k arena s.memory i=originalMatrix i
  pivotWords : (⟨s.registers 4,s.registers 5⟩:ℂ)=sourceMatrix k arena s.memory j j
  pivotNonzero : sourceMatrix k arena s.memory j j ≠ 0
  norm : s.registers 10=s.registers 4*s.registers 4+s.registers 5*s.registers 5
  lowFrame : ∀ r,r < 6 → s.registers r=initialRegs r
  outside : ∀ address,address < arena ∨ arena+2*k*k ≤ address → s.memory address=originalMemory address

theorem RowsData.pc_transfer {k source arena : ℕ} {j : Fin k}
    {A : Matrix (Fin k) (Fin k) ℂ} {memory registers : ℕ→ℝ} {row : ℕ} {s : MachineState}
    (h : RowsData k source arena j A memory registers row s) (pc : ℕ) :
    RowsData k source arena j A memory registers row {s with pc:=pc} := by
  rcases h with ⟨hc,hj,hi,hu,hd,hz,hr,hp,hn,hm,hf,ho⟩
  rcases hc with ⟨h0,h1,h2,hk,hs,ha,he,hw,hZero⟩
  exact ⟨⟨h0,h1,h2,hk,hs,ha,he,hw,hZero⟩,hj,hi,hu,hd,hz,hr,hp,hn,hm,hf,ho⟩

theorem RowsData.step {k source arena : ℕ} {j : Fin k}
    {A : Matrix (Fin k) (Fin k) ℂ} {memory registers : ℕ→ℝ} {row : ℕ} {s : MachineState}
    (h : RowsData k source arena j A memory registers row s) (hp : s.pc=81)
    (hj : j.val < row) (hr : row < k) :
    ∃ final,execute determinantProgram (rowTicks k j.val) s=some final ∧ final.pc=81 ∧
      RowsData k source arena j A memory registers (row+1) final := by
  let i : Fin k:=⟨row,hr⟩
  obtain ⟨final,he,hpc,hc,hrow,hjIndex,hmatrix,hdet,hupper,hzero,hprevious,hsmall,hnorm,houtside⟩:=
    eliminate_row k source arena i j s hp h.cached h.rowCounter h.pivot hj
      h.upper h.pivotNonzero h.pivotWords h.norm
  refine ⟨final,he,hpc,?_⟩
  refine ⟨hc,hjIndex,hrow,hupper,hdet.trans h.determinant,?_,?_,?_,?_,?_,?_,?_⟩
  · intro r hjr hrr
    by_cases hOld : r.val < row
    · have hri : r ≠ i := by intro heq;have hv:=congrArg Fin.val heq;dsimp [i] at hv;omega
      rw [hmatrix]
      simpa [subtractRow,Matrix.updateRow_ne hri] using h.cleared r hjr hOld
    · have heq : r=i := Fin.ext (by dsimp [i];omega)
      simpa only [heq] using hzero
  · intro r hle
    exact (hprevious r hle).trans (h.retained r hle)
  · rw [hsmall 4 (by omega),hsmall 5 (by omega),congrFun (hprevious j le_rfl) j]
    exact h.pivotWords
  · rw [congrFun (hprevious j le_rfl) j]
    exact h.pivotNonzero
  · rw [hnorm,hsmall 4 (by omega),hsmall 5 (by omega)]
    exact h.norm
  · intro r hr
    exact (hsmall r hr).trans (h.lowFrame r hr)
  · intro address ha
    exact (houtside address ha).trans (h.outside address ha)

theorem rows_loop (k source arena : ℕ) (j : Fin k)
    (A : Matrix (Fin k) (Fin k) ℂ) (memory registers : ℕ→ℝ) (row : ℕ)
    (s : MachineState) (hp : s.pc=81) (hj : j.val < row) (hr : row ≤ k)
    (h : RowsData k source arena j A memory registers row s) :
    ∃ final,execute determinantProgram (rowTicks k j.val*(k-row)+1) s=some final ∧ final.pc=127 ∧
      RowsData k source arena j A memory registers k final := by
  have loop : ∀ remaining row,k=row+remaining → j.val < row → ∀ state : MachineState,
      state.pc=81 → RowsData k source arena j A memory registers row state →
      ∃ final,execute determinantProgram (rowTicks k j.val*remaining+1) state=some final ∧
        final.pc=127 ∧ RowsData k source arena j A memory registers k final := by
    intro remaining
    induction remaining with
    | zero =>
      intro row hk _ state hpc hs
      have hrow : row=k := by omega
      refine ⟨{state with pc:=127},?_,rfl,?_⟩
      · simp [execute,step,determinantProgram,hpc,hs.rowCounter,hs.cached.order,hrow]
      · simpa only [hrow] using hs.pc_transfer 127
    | succ remaining ih =>
      intro row hk hj state hpc hs
      have hr : row < k := by omega
      obtain ⟨next,he,hNextPc,hn⟩:=hs.step hpc hj hr
      obtain ⟨final,hTail,hPc,hData⟩:=ih (row+1) (by omega) (by omega) next hNextPc hn
      refine ⟨final,?_,hPc,hData⟩
      rw [show rowTicks k j.val*(remaining+1)+1=
        rowTicks k j.val+(rowTicks k j.val*remaining+1) by ring,execute_add,he,Option.bind_some]
      exact hTail
  exact loop (k-row) row (by omega) hj s hp h

theorem eliminate_all_lower_rows (k source arena : ℕ) (j : Fin k) (s : MachineState)
    (hp : s.pc=81) (hc : Cached k source arena s) (hj : s.indices 42620=j.val)
    (hi : s.indices 42622=j.val+1)
    (hUpper : PartialUpper j.val (sourceMatrix k arena s.memory))
    (hPivot : sourceMatrix k arena s.memory j j ≠ 0)
    (hWords : (⟨s.registers 4,s.registers 5⟩:ℂ)=sourceMatrix k arena s.memory j j)
    (hNorm : s.registers 10=s.registers 4*s.registers 4+s.registers 5*s.registers 5) :
    ∃ final,execute determinantProgram (rowTicks k j.val*(k-(j.val+1))+1) s=some final ∧ final.pc=127 ∧
      rowTicks k j.val*(k-(j.val+1))+1 ≤ k*(27*k+20)+1 ∧
      Cached k source arena final ∧ final.indices 42620=j.val ∧ final.indices 42622=k ∧
      PartialUpper (j.val+1) (sourceMatrix k arena final.memory) ∧
      (sourceMatrix k arena final.memory).det=(sourceMatrix k arena s.memory).det ∧
      (∀ r : Fin k,r.val ≤ j.val → sourceMatrix k arena final.memory r=sourceMatrix k arena s.memory r) ∧
      (∀ r,r < 6 → final.registers r=s.registers r) ∧ final.registers 10=s.registers 10 ∧
      (∀ address,address < arena ∨ arena+2*k*k ≤ address → final.memory address=s.memory address) := by
  have hData : RowsData k source arena j (sourceMatrix k arena s.memory) s.memory s.registers (j.val+1) s := by
    refine ⟨hc,hj,hi,hUpper,rfl,?_,?_,hWords,hPivot,hNorm,?_,?_⟩
    · intro r h1 h2;omega
    · intro r _;rfl
    · intro r _;rfl
    · intro address _;rfl
  obtain ⟨final,he,hPc,hf⟩:=rows_loop k source arena j (sourceMatrix k arena s.memory)
    s.memory s.registers (j.val+1) s hp (by omega) (by have h:=j.isLt;omega) hData
  refine ⟨final,he,hPc,?_,hf.cached,hf.pivot,hf.rowCounter,?_,hf.determinant,hf.retained,hf.lowFrame,?_,hf.outside⟩
  · have hT : rowTicks k j.val ≤ 27*k+20 := by unfold rowTicks;omega
    have hCount : k-(j.val+1) ≤ k := Nat.sub_le _ _
    have hMul:=Nat.mul_le_mul hT hCount
    simpa only [Nat.mul_comm] using Nat.add_le_add_right hMul 1
  · apply partialUpper_succ (sourceMatrix k arena final.memory) j hf.upper
    intro r hr
    exact hf.cleared r hr r.isLt
  · rw [hf.norm,hf.lowFrame 4 (by omega),hf.lowFrame 5 (by omega),←hNorm]

end NLAExactPivotDeterminantDraft
