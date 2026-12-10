module

public import SpectralRegularisation

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAOffsetNodeRows

open DeterministicSpectralRegularisation NLAScalarTrialSelector NLARealRegisterFrames

def nodeRowsProgram : Program := [
  .indexLiteral 1 0 1,
  .indexLiteral 2 1 2,
  .indexAdd 3 7 1 3,
  .indexBranchLT 1 0 4 27,
  .read 0 5 5,
  .indexAdd 5 5 2 6,
  .read 1 5 7,
  .indexAdd 5 5 2 8,
  .read 2 6 9,
  .indexAdd 6 6 2 10,
  .read 3 6 11,
  .indexAdd 6 6 2 12,
  .mul 4 24 2 13,
  .mul 5 25 3 14,
  .sub 4 4 5 15,
  .mul 5 24 3 16,
  .mul 6 25 2 17,
  .add 5 5 6 18,
  .write 3 0 19,
  .indexAdd 3 3 2 20,
  .write 3 1 21,
  .indexAdd 3 3 2 22,
  .write 3 4 23,
  .indexAdd 3 3 2 24,
  .write 3 5 25,
  .indexAdd 3 3 2 26,
  .indexAdd 1 1 2 3,
  .halt]

theorem nodeRowsProgram_length : nodeRowsProgram.length = 28 := by decide
theorem nodeRowsProgram_index_writes : programIndexWritesBelow nodeRowsProgram 7 := by
  unfold programIndexWritesBelow
  decide
theorem nodeRowsProgram_real_writes : programRealWritesBelow nodeRowsProgram 7 := by
  unfold programRealWritesBelow
  decide

def loadState (s : MachineState) (a b : ℂ) : MachineState :=
  {s with
    pc := 12
    indices := Function.update (Function.update s.indices 5 (s.indices 5 + 2)) 6 (s.indices 6 + 2)
    registers := Function.update (Function.update (Function.update
      (Function.update s.registers 0 a.re) 1 a.im) 2 b.re) 3 b.im}

def productState (s : MachineState) : MachineState :=
  let re := Function.update s.registers 4 (s.registers 24 * s.registers 2)
  let re := Function.update re 5 (s.registers 25 * s.registers 3)
  let re := Function.update re 4 (s.registers 24 * s.registers 2 - s.registers 25 * s.registers 3)
  let re := Function.update re 5 (s.registers 24 * s.registers 3)
  let re := Function.update re 6 (s.registers 25 * s.registers 2)
  {s with
    pc := 18
    registers := Function.update re 5
      (s.registers 24 * s.registers 3 + s.registers 25 * s.registers 2)}

def storeState (s : MachineState) : MachineState :=
  let a := s.indices 3
  let mem := Function.update s.memory a (s.registers 0)
  let mem := Function.update mem (a + 1) (s.registers 1)
  let mem := Function.update mem (a + 2) (s.registers 4)
  let mem := Function.update mem (a + 3) (s.registers 5)
  {s with pc := 26, memory := mem, indices := Function.update s.indices 3 (a + 4)}

def rowResult (s : MachineState) (a b : ℂ) : MachineState := storeState (productState (loadState s a b))

theorem load_execute (s : MachineState) (a b : ℂ) (hpc : s.pc = 4) (hOne : s.indices 2 = 1)
    (hA : s.memory (s.indices 5) = a.re ∧ s.memory (s.indices 5 + 1) = a.im)
    (hB : s.memory (s.indices 6) = b.re ∧ s.memory (s.indices 6 + 1) = b.im) :
    execute nodeRowsProgram 8 s = some (loadState s a b) := by
  simp [execute, step, nodeRowsProgram, hpc, hOne, hA.1, hA.2, hB.1, hB.2,
    loadState, Nat.add_assoc, Function.update_idem]

theorem product_execute (s : MachineState) (hpc : s.pc = 12) :
    execute nodeRowsProgram 6 s = some (productState s) := by
  simp [execute, step, nodeRowsProgram, hpc, productState]

theorem store_execute (s : MachineState) (hpc : s.pc = 18) (hOne : s.indices 2 = 1) :
    execute nodeRowsProgram 8 s = some (storeState s) := by
  simp [execute, step, nodeRowsProgram, hpc, hOne, storeState,
    Nat.add_assoc, Function.update_idem]

theorem row_execute (s : MachineState) (a b : ℂ) (hpc : s.pc = 4) (hOne : s.indices 2 = 1)
    (hA : s.memory (s.indices 5) = a.re ∧ s.memory (s.indices 5 + 1) = a.im)
    (hB : s.memory (s.indices 6) = b.re ∧ s.memory (s.indices 6 + 1) = b.im) :
    execute nodeRowsProgram 22 s = some (rowResult s a b) :=
  NLAScalarTrialSelector.execute_trans _ 14 8 s _ _
    (NLAScalarTrialSelector.execute_trans _ 8 6 s _ _ (load_execute s a b hpc hOne hA hB)
      (product_execute _ rfl)) (store_execute _ rfl hOne)

def rowWrittenMemory (memory : ℕ → ℝ) (address : ℕ) (a b : ℂ) : ℕ → ℝ :=
  Function.update (Function.update (Function.update (Function.update memory address a.re)
    (address + 1) a.im) (address + 2) b.re) (address + 3) b.im

theorem rowResult_memory (s : MachineState) (a b t₀ : ℂ)
    (hRe : s.registers 24 = t₀.re) (hIm : s.registers 25 = t₀.im) :
    (rowResult s a b).memory = rowWrittenMemory s.memory (s.indices 3) a (t₀ * b) := by
  simp [rowResult, storeState, productState, loadState, rowWrittenMemory,
    hRe, hIm, Complex.mul_re, Complex.mul_im]

theorem rowWritten_values (memory : ℕ → ℝ) (address : ℕ) (a b : ℂ) (k : ℕ) (hk : k < 4) :
    rowWrittenMemory memory address a b (address + k) = nodeWords a b k := by
  interval_cases k <;> simp [rowWrittenMemory, nodeWords]

theorem rowWritten_other (memory : ℕ → ℝ) (address : ℕ) (a b : ℂ) (k : ℕ)
    (hk : k < address ∨ address + 4 ≤ k) : rowWrittenMemory memory address a b k = memory k := by
  simp only [rowWrittenMemory]
  repeat rw [Function.update_of_ne (by omega)]

structure RowsInv (m pb qb out : ℕ) (a b : ℕ → ℂ) (t₀ : ℂ) (initial : MachineState)
    (j : ℕ) (s : MachineState) : Prop where
  count : s.indices 0 = m
  one : s.indices 2 = 1
  left : s.indices 5 = pb + 2 * j
  right : s.indices 6 = qb + 2 * j
  output : s.indices 3 = out + 4 * j
  phaseRe : s.registers 24 = t₀.re
  phaseIm : s.registers 25 = t₀.im
  rows : ∀ i < j, ∀ k < 4, s.memory (out + 4 * i + k) = nodeWords (a i) (t₀ * b i) k
  outside : ∀ addr, addr < out ∨ out + 4 * j ≤ addr → s.memory addr = initial.memory addr

theorem rowsInv_pc {m pb qb out j : ℕ} {a b : ℕ → ℂ} {t₀ : ℂ} {initial s : MachineState}
    (h : RowsInv m pb qb out a b t₀ initial j s) (pc : ℕ) :
    RowsInv m pb qb out a b t₀ initial j {s with pc := pc} :=
  ⟨h.count, h.one, h.left, h.right, h.output, h.phaseRe, h.phaseIm, h.rows, h.outside⟩

theorem rowsInv_next {m pb qb out j : ℕ} {a b : ℕ → ℂ} {t₀ : ℂ} {initial : MachineState}
    (s : MachineState) (h : RowsInv m pb qb out a b t₀ initial j s) :
    RowsInv m pb qb out a b t₀ initial (j + 1)
      (countedLoopBump (rowResult {s with pc := 4} (a j) (b j)) 1 2 3) := by
  have hMem := rowResult_memory {s with pc := 4} (a j) (b j) t₀ h.phaseRe h.phaseIm
  constructor
  · simpa [countedLoopBump, rowResult, storeState, productState, loadState] using h.count
  · simpa [countedLoopBump, rowResult, storeState, productState, loadState] using h.one
  · simp [countedLoopBump, rowResult, storeState, productState, loadState, h.left,
      Nat.mul_add, Nat.add_assoc]
  · simp [countedLoopBump, rowResult, storeState, productState, loadState, h.right,
      Nat.mul_add, Nat.add_assoc]
  · simp [countedLoopBump, rowResult, storeState, productState, loadState, h.output,
      Nat.mul_add,Nat.add_assoc]
  · simpa [countedLoopBump, rowResult, storeState, productState, loadState] using h.phaseRe
  · simpa [countedLoopBump, rowResult, storeState, productState, loadState] using h.phaseIm
  · intro i hi k hk
    change (rowResult {s with pc := 4} (a j) (b j)).memory (out + 4 * i + k) = _
    rw [hMem, h.output]
    by_cases hij : i < j
    · rw [rowWritten_other _ _ _ _ _ (Or.inl (by omega))]
      exact h.rows i hij k hk
    · have hij' : i = j := by omega
      subst i
      simpa only [Nat.add_assoc] using rowWritten_values s.memory (out+4*j) (a j) (t₀*b j) k hk
  · intro addr hAddr
    change (rowResult {s with pc := 4} (a j) (b j)).memory addr = _
    rw [hMem, h.output, rowWritten_other _ _ _ _ _ (by rcases hAddr with h|h;exact Or.inl (by omega);exact Or.inr (by omega))]
    exact h.outside addr (by rcases hAddr with h|h;exact Or.inl (by omega);exact Or.inr (by omega))

theorem rows_body (m pb qb out : ℕ) (a b : ℕ → ℂ) (t₀ : ℂ) (initial : MachineState)
    (hP : pb+2*m ≤ out) (hQ : qb+2*m ≤ out)
    (hA : ∀ i < m, initial.memory (pb + 2 * i) = (a i).re ∧
      initial.memory (pb + 2 * i + 1) = (a i).im)
    (hB : ∀ i < m, initial.memory (qb + 2 * i) = (b i).re ∧
      initial.memory (qb + 2 * i + 1) = (b i).im)
    (j : ℕ) (s : MachineState) (hj : j < m)
    (h : RowsInv m pb qb out a b t₀ initial j s) :
    execute nodeRowsProgram 22 {s with pc := 4} =
      some (rowResult {s with pc := 4} (a j) (b j)) := by
  apply row_execute {s with pc := 4} (a j) (b j) rfl h.one
  · change s.memory (s.indices 5) = _ ∧ s.memory (s.indices 5 + 1) = _
    rw [h.left]
    exact ⟨(h.outside _ (Or.inl (by omega))).trans (hA j hj).1,
      (h.outside _ (Or.inl (by omega))).trans (hA j hj).2⟩
  · change s.memory (s.indices 6) = _ ∧ s.memory (s.indices 6 + 1) = _
    rw [h.right]
    exact ⟨(h.outside _ (Or.inl (by omega))).trans (hB j hj).1,
      (h.outside _ (Or.inl (by omega))).trans (hB j hj).2⟩

def readyState (s : MachineState) : MachineState :=
  {s with
    pc := 3
    indices := Function.update (Function.update (Function.update s.indices 1 0) 2 1) 3 (s.indices 7)}

theorem ready_execute (s : MachineState) (hpc : s.pc = 0) :
    execute nodeRowsProgram 3 s = some (readyState s) := by
  simp [execute, step, nodeRowsProgram, hpc, readyState]

theorem ready_invariant (m pb qb out : ℕ) (a b : ℕ → ℂ) (t₀ : ℂ) (s : MachineState)
    (hM : s.indices 0 = m) (hP : s.indices 5 = pb) (hQ : s.indices 6 = qb)
    (hRe : s.registers 24 = t₀.re) (hIm : s.registers 25 = t₀.im) (hOut : s.indices 7=out) :
    RowsInv m pb qb out a b t₀ s 0 (readyState s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, hRe, hIm, ?_, ?_⟩
  · simpa [readyState] using hM
  · simp [readyState]
  · simpa [readyState] using hP
  · simpa [readyState] using hQ
  · simp [readyState,hOut]
  · intro i hi
    omega
  · intros
    rfl

/-- Ordinary operand value arrays end before the fresh arbitrary output base. -/
theorem nodeRowsProgram_correct (m pb qb out : ℕ) (a b : ℕ → ℂ) (t₀ : ℂ) (s : MachineState)
    (hP : pb+2*m ≤ out) (hQ : qb+2*m ≤ out) (hpc : s.pc = 0)
    (hM : s.indices 0 = m) (hPb : s.indices 5 = pb) (hQb : s.indices 6 = qb)
    (hRe : s.registers 24 = t₀.re) (hIm : s.registers 25 = t₀.im) (hOut : s.indices 7=out)
    (hA : ∀ i < m, s.memory (pb + 2 * i) = (a i).re ∧ s.memory (pb + 2 * i + 1) = (a i).im)
    (hB : ∀ i < m, s.memory (qb + 2 * i) = (b i).re ∧ s.memory (qb + 2 * i + 1) = (b i).im) :
    ∃ t u, execute nodeRowsProgram t s = some u ∧ Halted nodeRowsProgram u ∧
      u.pc = 27 ∧ t ≤ 24 * m + 4 ∧ (∀ i<m,∀ k<4,u.memory (out+4*i+k)=nodeWords (a i) (t₀*b i) k) ∧
      (∀ addr, addr<out ∨ out+4*m≤addr → u.memory addr=s.memory addr) ∧
      u.indices 0 = m ∧ u.indices 3 = out+4*m ∧
      u.indices 5 = pb + 2 * m ∧ u.indices 6 = qb + 2 * m ∧
      (∀ r, 7 ≤ r → u.indices r = s.indices r) ∧
      (∀ r, 7 ≤ r → u.registers r = s.registers r) := by
  have hReady := ready_invariant m pb qb out a b t₀ s hM hPb hQb hRe hIm hOut
  obtain ⟨t, u, he, hp, hj, hlim, hone, hu, ht⟩ := countedLoop_execution
    nodeRowsProgram 1 0 2 3 4 26 27 m 22 (by decide) (by decide) (by decide) (by decide)
    (RowsInv m pb qb out a b t₀ s)
    (fun j v hj hvpc hvj hvlim hvone hv => by
      refine ⟨22, rowResult {v with pc := 4} (a j) (b j),
        rows_body m pb qb out a b t₀ s hP hQ hA hB j v hj hv, le_rfl, rfl, ?_, ?_, ?_,
        rowsInv_next v hv⟩
      · simpa [rowResult, storeState, productState, loadState] using hvj
      · simpa [rowResult, storeState, productState, loadState] using hvlim
      · simpa [rowResult, storeState, productState, loadState] using hvone)
    m 0 (readyState s) (by omega) rfl (by simp [readyState]) hReady.count hReady.one hReady
  have hAll := NLAScalarTrialSelector.execute_trans _ 3 t s (readyState s) u (ready_execute s hpc) he
  have hFinal : RowsInv m pb qb out a b t₀ s m u := rowsInv_pc hu u.pc
  refine ⟨3 + t, u, hAll, ?_, hp, by omega, hFinal.rows, hFinal.outside, hFinal.count,
    hFinal.output, hFinal.left, hFinal.right, ?_, ?_⟩
  · simp [Halted, nodeRowsProgram, hp]
  · exact execute_keeps_large_indices nodeRowsProgram 7 _ s u nodeRowsProgram_index_writes hAll
  · exact execute_keeps_large_reals nodeRowsProgram 7 _ s u nodeRowsProgram_real_writes hAll

theorem nodeRowsProgram_in_caller (before after : Program) (stop : Instruction)
    (m pb qb out : ℕ) (a b : ℕ → ℂ) (t₀ : ℂ) (s : MachineState)
    (hP : pb+2*m ≤ out) (hQ : qb+2*m ≤ out) (hpc : s.pc = before.length)
    (hM : s.indices 0 = m) (hPb : s.indices 5 = pb) (hQb : s.indices 6 = qb)
    (hRe : s.registers 24 = t₀.re) (hIm : s.registers 25 = t₀.im) (hOut : s.indices 7=out)
    (hA : ∀ i < m, s.memory (pb + 2 * i) = (a i).re ∧ s.memory (pb + 2 * i + 1) = (a i).im)
    (hB : ∀ i < m, s.memory (qb + 2 * i) = (b i).re ∧ s.memory (qb + 2 * i + 1) = (b i).im) :
    ∃ t u, execute (embedProgram before nodeRowsProgram after stop) t s = some u ∧
      (embedProgram before nodeRowsProgram after stop)[u.pc]? = some stop ∧
      u.pc = before.length + 27 ∧ t ≤ 24 * m + 4 ∧ (∀ i<m,∀ k<4,u.memory (out+4*i+k)=nodeWords (a i) (t₀*b i) k) ∧
      (∀ addr, addr<out ∨ out+4*m≤addr → u.memory addr=s.memory addr) ∧
      u.indices 0 = m ∧ u.indices 3 = out+4*m ∧
      u.indices 5 = pb + 2 * m ∧ u.indices 6 = qb + 2 * m ∧
      (∀ r, 7 ≤ r → u.indices r = s.indices r) ∧
      (∀ r, 7 ≤ r → u.registers r = s.registers r) := by
  obtain ⟨t, u, he, hh, hp, ht, hRows, hOutside, h0, h3, h5, h6, hi, hr⟩ :=
    nodeRowsProgram_correct m pb qb out a b t₀ {s with pc := 0} hP hQ rfl hM hPb hQb hRe hIm hOut hA hB
  have hStart : relocateState before.length {s with pc := 0} = s := by
    change {s with pc := before.length + 0} = s
    rw [Nat.add_zero, ← hpc]
  have hRun := embedProgram_execute before nodeRowsProgram after stop t {s with pc := 0} u he
  rw [hStart] at hRun
  exact ⟨t, relocateState before.length u, hRun,
    embedProgram_halt_target before nodeRowsProgram after stop u hh,
    congrArg (before.length + ·) hp, ht, hRows, hOutside, h0, h3, h5, h6, hi, hr⟩

end NLAOffsetNodeRows
