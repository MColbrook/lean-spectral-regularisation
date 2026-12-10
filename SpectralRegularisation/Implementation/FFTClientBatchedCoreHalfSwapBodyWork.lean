module

/- Attributed source port of BatchedCoreHalfSwapBodyWork; original pinned source SHA256 b61403253c2b08f455574ddaf35e5d66bbe7872ec7dd3a9de0c7eb0d70fbb810. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreHalfSwapCopyWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreHalfSwapBody
open DeterministicSpectralRegularisation
open NLAFFTClientBatchedCoreHalfSwapProgram NLAFFTClientBatchedCoreHalfSwapData
open NLAFFTClientBatchedCoreHalfSwapControl NLAFFTClientBatchedCoreHalfSwapCopy

theorem body_execute (E h source output row : ℕ) (initial s : MachineState)
    (hBefore : source+4*h*E ≤ output) (hr : row<E) (hpc : s.pc=address 2)
    (hInv : Invariant E h source output initial row s) :
    ∃ ticks t, execute swapProgram ticks s=some t ∧ ticks ≤ 24*h+24 ∧
      swapProgram[t.pc]?=some (.indexAdd 12304 12304 12306 (address 1)) ∧
      t.indices 12304=row ∧ t.indices 12300=E ∧ t.indices 12306=1 ∧
      Invariant E h source output initial (row+1)
        (countedLoopBump t 12304 12306 (address 1)) := by
  have hRowBound : source+4*h*row+4*h ≤ output := by
    have hm := Nat.mul_le_mul_left (4*h) (show row+1 ≤ E by omega)
    nlinarith
  have hOutputBound : output+4*h*row+4*h ≤ output+4*h*E := by
    have hm := Nat.mul_le_mul_left (4*h) (show row+1 ≤ E by omega)
    nlinarith
  obtain ⟨th,high,heh,hph,hth,hch,hhWords,hhMem,hhIdx,hhReal⟩ :=
    half_copy_execute true E h source output row s hr hBefore hpc hInv.cached
  have highWords : ∀ z<2*h, high.memory (output+4*h*row+z)=s.memory (source+4*h*row+2*h+z) := by
    simpa using hhWords
  have highMem : ∀ z, z<output+4*h*row ∨ output+4*h*row+2*h ≤ z → high.memory z=s.memory z := by
    simpa using hhMem
  obtain ⟨tl,low,hel,hpl,htl,hcl,hlWords,hlMem,hlIdx,hlReal⟩ :=
    half_copy_execute false E h source output row high hr hBefore hph hch
  have lowWords : ∀ z<2*h, low.memory (output+4*h*row+2*h+z)=high.memory (source+4*h*row+z) := by
    simpa using hlWords
  have lowMem : ∀ z, z<output+4*h*row+2*h ∨ output+4*h*row+2*h+2*h ≤ z → low.memory z=high.memory z := by
    simpa using hlMem
  have hAll : Swapped low.memory initial.memory source output (row+1) h := by
    intro j hj z hz
    by_cases hPrev : j<row
    · have hjm := Nat.mul_le_mul_left (4*h) (show j+1 ≤ row by omega)
      have hlo : output+4*h*j+z<output+4*h*row := by nlinarith
      have hhi : output+4*h*j+2*h+z<output+4*h*row := by nlinarith
      constructor
      · exact (lowMem _ (Or.inl (by omega))).trans ((highMem _ (Or.inl hlo)).trans (hInv.swapped j hPrev z hz).1)
      · exact (lowMem _ (Or.inl (by omega))).trans ((highMem _ (Or.inl hhi)).trans (hInv.swapped j hPrev z hz).2)
    · have hjr : j=row := by omega
      subst j
      constructor
      · exact (lowMem _ (Or.inl (by omega))).trans ((highWords z hz).trans (hInv.memoryFrame _ (Or.inl (by omega))))
      · exact (lowWords z hz).trans ((highMem _ (Or.inl (by omega))).trans (hInv.memoryFrame _ (Or.inl (by omega))))
  obtain ⟨t,heAdvance,hAt,hRow,hE,h1,hCached,hMemory,hReal,hIndex⟩ :=
    advance_execute E h source output row low hpl hcl
  have hExec : execute swapProgram (th+tl+2) s=some t := by
    rw [execute_add,execute_add,heh,Option.bind_some,hel,Option.bind_some]
    exact heAdvance
  refine ⟨th+tl+2,t,hExec,by omega,hAt,hRow,hE,h1,hCached,?_,?_,?_,?_⟩
  · change Swapped t.memory initial.memory source output (row+1) h
    simpa only [hMemory] using hAll
  · intro z hz
    change t.memory z=initial.memory z
    have hhOut : z<output+4*h*row ∨ output+4*h*row+2*h ≤ z := by omega
    have hlOut : z<output+4*h*row+2*h ∨ output+4*h*row+2*h+2*h ≤ z := by omega
    exact (congrFun hMemory z).trans ((lowMem z hlOut).trans ((highMem z hhOut).trans (hInv.memoryFrame z hz)))
  · intro i hi
    change (Function.update t.indices 12304 (t.indices 12304+t.indices 12306)) i=initial.indices i
    rw [Function.update_of_ne (by omega : i≠12304)]
    exact (hIndex i hi).trans ((hlIdx i (by omega)).trans ((hhIdx i (by omega)).trans (hInv.indexFrame i hi)))
  · intro i hi
    change t.registers i=initial.registers i
    exact (congrFun hReal i).trans ((hlReal i hi).trans ((hhReal i hi).trans (hInv.realFrame i hi)))

end NLAFFTClientBatchedCoreHalfSwapBody
