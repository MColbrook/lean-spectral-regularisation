module

public import SpectralRegularisation.Implementation.ExactPivotDeterminantSetupDraftWork
public import SpectralRegularisation.Implementation.ExactPivotDeterminantInvariantDraftWork

@[expose] public section

/-! Register preservation across the copy loop. The added low-register frame supplies cached
inputs and accumulator initialization. -/
noncomputable section
set_option autoImplicit false
namespace NLAExactPivotDeterminantDraft
open DeterministicSpectralRegularisation NLAPolynomialDegree

theorem copiedWord_keeps_indices (s : MachineState) (value : ℝ) (r : ℕ) (hr : r < 42610) :
    (copiedWord s value).indices r=s.indices r := by
  simp [copiedWord,show r≠42610 by omega,show r≠42611 by omega,show r≠42612 by omega]

theorem copiedWord_keeps_reals (s : MachineState) (value : ℝ) (r : ℕ) (hr : r < 4) :
    (copiedWord s value).registers r=s.registers r := by
  simp [copiedWord,show r≠4 by omega]

theorem CopyInvariant.pc_transfer {original : ℕ→ℝ} {count source arena j : ℕ} {s : MachineState}
    (h : CopyInvariant original count source arena j s) (pc : ℕ) :
    CopyInvariant original count source arena j {s with pc:=pc} := by
  rcases h with ⟨hn,h1,hj,hs,ha,hm⟩
  exact ⟨hn,h1,hj,hs,ha,hm⟩

theorem copy_loop_framed (original : ℕ→ℝ) (count source arena : ℕ)
    (hSeparate : source+count ≤ arena) (s : MachineState) (hp : s.pc=15)
    (h : CopyInvariant original count source arena 0 s) :
    ∃ final,execute determinantProgram (7*count+1) s=some final ∧ final.pc=22 ∧
      CopyInvariant original count source arena count final ∧
      (∀ r,r < 42610 → final.indices r=s.indices r) ∧
      (∀ r,r < 4 → final.registers r=s.registers r) := by
  have loop : ∀ remaining j,count=j+remaining → ∀ state : MachineState,
      state.pc=15 → CopyInvariant original count source arena j state →
      ∃ final,execute determinantProgram (7*remaining+1) state=some final ∧ final.pc=22 ∧
        CopyInvariant original count source arena count final ∧
        (∀ r,r < 42610 → final.indices r=state.indices r) ∧
        (∀ r,r < 4 → final.registers r=state.registers r) := by
    intro remaining
    induction remaining with
    | zero =>
      intro j hj state hpc hs
      have heq : j=count := by omega
      refine ⟨{state with pc:=22},?_,rfl,?_,?_,?_⟩
      · simp [execute,step,determinantProgram,hpc,hs.counter,hs.count,heq]
      · simpa only [heq] using hs.pc_transfer 22
      · intro r _;rfl
      · intro r _;rfl
    | succ remaining ih =>
      intro j hj state hpc hs
      have hlt : j<count := by omega
      let next:=copiedWord state (state.memory (state.indices 42611))
      have hGuard : execute determinantProgram 1 state=some {state with pc:=16} := by
        simp [execute,step,determinantProgram,hpc,hs.counter,hs.count,hlt]
      have hBody : execute determinantProgram 7 state=some next := by
        rw [show 7=1+6 from rfl,execute_add,hGuard,Option.bind_some]
        simpa only [next,copiedWord] using copiedWord_execute {state with pc:=16} rfl hs.one
          (state.memory (state.indices 42611)) rfl
      have hn:=copyInvariant_next original count source arena j hSeparate hlt state hs
      obtain ⟨final,he,hpc,hd,hi,hr⟩:=ih (j+1) (by omega) next rfl hn
      refine ⟨final,?_,hpc,hd,?_,?_⟩
      · rw [show 7*(remaining+1)+1=7+(7*remaining+1) by omega,execute_add,hBody,Option.bind_some]
        exact he
      · intro r hlt
        exact (hi r hlt).trans (copiedWord_keeps_indices state _ r hlt)
      · intro r hlt
        exact (hr r hlt).trans (copiedWord_keeps_reals state _ r hlt)
  exact loop count 0 (by omega) s hp h

theorem copied_sourceMatrix (k source arena : ℕ) (memory : ℕ→ℝ) :
    sourceMatrix k arena (memoryBlockWrite memory arena (2*k*k) (fun q=>memory (source+q)))=
      sourceMatrix k source memory := by
  ext row col
  have hIndex : row.val*k+col.val < k*k := by
    calc
      _ < row.val*k+k := Nat.add_lt_add_left col.isLt _
      _ = (row.val+1)*k := by ring
      _ ≤ k*k := Nat.mul_le_mul_right k row.isLt
  have hR : 2*(row.val*k+col.val) < 2*k*k := by nlinarith
  have hI : 2*(row.val*k+col.val)+1 < 2*k*k := by nlinarith
  apply Complex.ext
  · exact memoryBlockWrite_inside memory arena (2*k*k) (fun q=>memory (source+q)) _ hR
  · change memoryBlockWrite memory arena (2*k*k) (fun q=>memory (source+q))
        (arena+2*(row.val*k+col.val)+1)=memory (source+2*(row.val*k+col.val)+1)
    simpa only [Nat.add_assoc] using
      memoryBlockWrite_inside memory arena (2*k*k) (fun q=>memory (source+q)) _ hI

def pivotInitialized (s : MachineState) : MachineState :=
  {s with pc:=23,indices:=Function.update s.indices 42620 0}

theorem setup_pivot_invariant (k source arena : ℕ) (initial : MachineState)
    (hp : initial.pc=0) (hK : initial.indices 0=k) (hS : initial.indices 15=source)
    (hA : initial.indices 17=arena) (hSeparate : source+2*k*k ≤ arena) :
    ∃ final,execute determinantProgram (14*k*k+17) initial=some final ∧
      PivotInvariant k source arena 0 1 initial final := by
  have hReady : Cached k source arena (copyReady initial) := by
    constructor <;> simp [copyReady,pointersReady,countReady,hK,hS,hA,
      Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
  obtain ⟨copied,hCopy,hPc,hData,hIndices,hReals⟩:=copy_loop_framed initial.memory (2*k*k) source arena
    hSeparate (copyReady initial) rfl (copyReady_invariant initial k source arena hK hS hA)
  have hCached : Cached k source arena copied := by
    constructor
    · exact (hIndices 42600 (by omega)).trans hReady.zero
    · exact (hIndices 42601 (by omega)).trans hReady.one
    · exact (hIndices 42602 (by omega)).trans hReady.two
    · exact (hIndices 42603 (by omega)).trans hReady.order
    · exact (hIndices 42604 (by omega)).trans hReady.source
    · exact (hIndices 42605 (by omega)).trans hReady.arena
    · exact (hIndices 42606 (by omega)).trans hReady.entries
    · exact (hIndices 42607 (by omega)).trans hReady.words
    · exact (hReals 0 (by omega)).trans hReady.realZero
  let final:=pivotInitialized copied
  have hLast : execute determinantProgram 1 copied=some final := by
    simp [execute,step,determinantProgram,hPc,hCached.zero,final,pivotInitialized]
  have hAll : execute determinantProgram (14*k*k+17) initial=some final := by
    rw [show 14*k*k+17=15+((7*(2*k*k)+1)+1) by ring,execute_add,
      setup_execute initial hp,Option.bind_some,execute_add,hCopy,Option.bind_some]
    exact hLast
  have hMatrix : sourceMatrix k arena final.memory=sourceMatrix k source initial.memory := by
    change sourceMatrix k arena copied.memory=_
    rw [hData.words,copied_sourceMatrix]
  have hFinalCache : Cached k source arena final := by
    rcases hCached with ⟨h0,h1,h2,hk,hs,ha,hn,hw,hz⟩
    exact ⟨by simpa [final,pivotInitialized] using h0,by simpa [final,pivotInitialized] using h1,
      by simpa [final,pivotInitialized] using h2,by simpa [final,pivotInitialized] using hk,
      by simpa [final,pivotInitialized] using hs,by simpa [final,pivotInitialized] using ha,
      by simpa [final,pivotInitialized] using hn,by simpa [final,pivotInitialized] using hw,hz⟩
  refine ⟨final,hAll,rfl,hFinalCache,by simp [final,pivotInitialized],by omega,Or.inl rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [hMatrix,one_mul]
  · have h2 : copied.registers 2=1 := by simpa [copyReady] using hReals 2 (by omega)
    have h3 : copied.registers 3=0 := by simpa [copyReady] using hReals 3 (by omega)
    apply Complex.ext <;> simp [final,pivotInitialized,leadingProduct,h2,h3]
  · intro i col hc _;omega
  · intro i hi;omega
  · intro address ha
    change copied.memory address=initial.memory address
    rw [hData.words]
    exact memoryBlockWrite_outside initial.memory arena (2*k*k)
      (fun q=>initial.memory (source+q)) address ha
  · exact (determinant_high_frames initial final _ hAll).1
  · exact (determinant_high_frames initial final _ hAll).2

end NLAExactPivotDeterminantDraft
