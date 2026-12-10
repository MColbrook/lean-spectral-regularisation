module

public import SpectralRegularisation.Implementation.ExactPivotDeterminantSwapPrefixDraftWork
public import SpectralRegularisation.Implementation.ExactPivotDeterminantInvariantDraftWork

@[expose] public section

/-! The actual full-row swap loop. Prefix matrices and memory snapshots are proof-local
invariants derived from actual writes. -/
noncomputable section
set_option autoImplicit false
namespace NLAExactPivotDeterminantDraft
open DeterministicSpectralRegularisation

theorem cached_swapBumped (k source arena : ℕ) (s : MachineState) (h : Cached k source arena s) :
    Cached k source arena (swapBumped s) := by
  constructor
  · exact (swapBody_keeps_small_indices s 42600 (by omega)).trans h.zero
  · exact (swapBody_keeps_small_indices s 42601 (by omega)).trans h.one
  · exact (swapBody_keeps_small_indices s 42602 (by omega)).trans h.two
  · exact (swapBody_keeps_small_indices s 42603 (by omega)).trans h.order
  · exact (swapBody_keeps_small_indices s 42604 (by omega)).trans h.source
  · exact (swapBody_keeps_small_indices s 42605 (by omega)).trans h.arena
  · exact (swapBody_keeps_small_indices s 42606 (by omega)).trans h.entries
  · exact (swapBody_keeps_small_indices s 42607 (by omega)).trans h.words
  · exact (swapBody_keeps_small_reals s 0 (by omega)).trans h.realZero

structure SwapData (k source arena : ℕ) (j p : Fin k)
    (A : Matrix (Fin k) (Fin k) ℂ) (memory registers : ℕ→ℝ)
    (column : ℕ) (s : MachineState) : Prop where
  cached : Cached k source arena s
  pivot : s.indices 42620=j.val
  search : s.indices 42621=p.val
  counter : s.indices 42624=column
  matrix : sourceMatrix k arena s.memory=swapPrefix A j p column
  outside : ∀ address,address < arena ∨ arena+2*k*k ≤ address → s.memory address=memory address
  lowFrame : ∀ r,r < 4 → s.registers r=registers r

theorem SwapData.pc_transfer {k source arena : ℕ} {j p : Fin k}
    {A : Matrix (Fin k) (Fin k) ℂ} {memory registers : ℕ→ℝ} {column : ℕ} {s : MachineState}
    (h : SwapData k source arena j p A memory registers column s) (pc : ℕ) :
    SwapData k source arena j p A memory registers column {s with pc:=pc} := by
  rcases h with ⟨hc,hj,hp,ht,hm,ho,hr⟩
  rcases hc with ⟨h0,h1,h2,hk,hs,ha,hn,hw,hz⟩
  exact ⟨⟨h0,h1,h2,hk,hs,ha,hn,hw,hz⟩,hj,hp,ht,hm,ho,hr⟩

theorem SwapData.next {k source arena : ℕ} {j p : Fin k}
    {A : Matrix (Fin k) (Fin k) ℂ} {memory registers : ℕ→ℝ} {column : ℕ} {s : MachineState}
    (h : SwapData k source arena j p A memory registers column s)
    (hc : column < k) (hjp : j ≠ p) :
    SwapData k source arena j p A memory registers (column+1) (swapBumped s) := by
  refine ⟨cached_swapBumped k source arena s h.cached,?_,?_,?_,?_,?_,?_⟩
  · exact (swapBody_keeps_small_indices s 42620 (by omega)).trans h.pivot
  · exact (swapBody_keeps_small_indices s 42621 (by omega)).trans h.search
  · rw [swapBody_counter,h.counter,h.cached.one]
  · let c : Fin k:=⟨column,hc⟩
    have he:=swapBody_matrix k arena j p c s h.cached.order h.pivot h.search h.counter
      h.cached.arena h.cached.one h.cached.two
    rw [h.matrix] at he
    exact he.trans (swapPrefix_next A j p c hjp)
  · intro address ha
    exact (swapBody_outside k arena j p ⟨column,hc⟩ s h.cached.order h.pivot h.search
      h.counter h.cached.arena h.cached.one h.cached.two address ha).trans (h.outside address ha)
  · intro r hr
    exact (swapBody_keeps_small_reals s r hr).trans (h.lowFrame r hr)

theorem swap_loop (k source arena : ℕ) (j p : Fin k)
    (A : Matrix (Fin k) (Fin k) ℂ) (memory registers : ℕ→ℝ) (column : ℕ)
    (s : MachineState) (hp : s.pc=39) (hc : column ≤ k) (hjp : j ≠ p)
    (h : SwapData k source arena j p A memory registers column s) :
    ∃ final,execute determinantProgram (21*(k-column)+1) s=some final ∧ final.pc=60 ∧
      SwapData k source arena j p A memory registers k final := by
  have loop : ∀ remaining column,k=column+remaining → ∀ state : MachineState,
      state.pc=39 → SwapData k source arena j p A memory registers column state →
      ∃ final,execute determinantProgram (21*remaining+1) state=some final ∧ final.pc=60 ∧
        SwapData k source arena j p A memory registers k final := by
    intro remaining
    induction remaining with
    | zero =>
      intro column hk state hpc hs
      have heq : column=k := by omega
      refine ⟨{state with pc:=60},?_,rfl,?_⟩
      · simp [execute,step,determinantProgram,hpc,hs.counter,hs.cached.order,heq]
      · simpa only [heq] using hs.pc_transfer 60
    | succ remaining ih =>
      intro column hk state hpc hs
      have hc : column < k := by omega
      let entry : MachineState:={state with pc:=40}
      have hd : SwapData k source arena j p A memory registers column entry := hs.pc_transfer 40
      have hGuard : execute determinantProgram 1 state=some entry := by
        simp [execute,step,determinantProgram,hpc,hs.counter,hs.cached.order,hc,entry]
      let next:=swapBumped entry
      have hn : SwapData k source arena j p A memory registers (column+1) next := hd.next hc hjp
      have hPrefix : execute determinantProgram 21 state=some next := by
        rw [show 21=1+20 from rfl,execute_add,hGuard,Option.bind_some]
        exact swapBody_execute entry rfl
      obtain ⟨final,he,hf,ht⟩:=ih (column+1) (by omega) next rfl hn
      refine ⟨final,?_,hf,ht⟩
      rw [show 21*(remaining+1)+1=21+(21*remaining+1) by omega,execute_add,hPrefix,Option.bind_some]
      exact he
  exact loop (k-column) column (by omega) s hp h

theorem swap_rows_correct (k source arena : ℕ) (j p : Fin k) (s : MachineState)
    (hp : s.pc=39) (hc : Cached k source arena s)
    (hj : s.indices 42620=j.val) (hP : s.indices 42621=p.val)
    (hColumn : s.indices 42624=0) (hjp : j ≠ p) :
    ∃ final,execute determinantProgram (21*k+1) s=some final ∧ final.pc=60 ∧
      Cached k source arena final ∧ final.indices 42620=j.val ∧ final.indices 42621=p.val ∧
      sourceMatrix k arena final.memory=swapRows (sourceMatrix k arena s.memory) j p ∧
      (sourceMatrix k arena final.memory).det=-(sourceMatrix k arena s.memory).det ∧
      (∀ r,r < 4 → final.registers r=s.registers r) ∧
      (∀ address,address < arena ∨ arena+2*k*k ≤ address → final.memory address=s.memory address) := by
  have hd : SwapData k source arena j p (sourceMatrix k arena s.memory) s.memory s.registers 0 s := by
    refine ⟨hc,hj,hP,hColumn,(swapPrefix_initial _ j p).symm,?_,?_⟩
    · intro address _;rfl
    · intro r _;rfl
  obtain ⟨final,he,hpc,hf⟩:=swap_loop k source arena j p (sourceMatrix k arena s.memory)
    s.memory s.registers 0 s hp (by omega) hjp hd
  have hm:=hf.matrix.trans (swapPrefix_complete _ j p)
  refine ⟨final,by simpa using he,hpc,hf.cached,hf.pivot,hf.search,hm,?_,hf.lowFrame,hf.outside⟩
  rw [hm,swapRows_det _ j p hjp]

end NLAExactPivotDeterminantDraft
