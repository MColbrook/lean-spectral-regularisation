module

public import SpectralRegularisation.Implementation.RootSeedToeplitzBodyWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedToeplitzMachine
open DeterministicSpectralRegularisation NLAPolynomialDegree NLARootSeedKrylovMachine

structure LoopData (initial s : MachineState) (j : ℕ) : Prop where
  cache : Cache initial s
  counter : s.indices 66006=j
  done : ∀row < j,∀col < initial.indices 0,
    readComplex s.memory (initial.indices 16) (initial.indices 0*row+col)=
      if row ≤ col then readComplex initial.memory (initial.indices 15) (col-row) else 0
  future : ∀row, j ≤ row → row < initial.indices 0 → ∀col < initial.indices 0,
    readComplex s.memory (initial.indices 16) (initial.indices 0*row+col)=0
  outside : SpanFrame initial s (initial.indices 16) (initial.indices 0*initial.indices 0)
  indices : ∀i,66100 ≤ i → s.indices i=initial.indices i
  reals : ∀r,10 ≤ r → s.registers r=initial.registers r

theorem LoopData.pc_transfer {initial s : MachineState} {j : ℕ}
    (h : LoopData initial s j) (pc : ℕ) : LoopData initial {s with pc:=pc} j :=
  ⟨h.cache.pc_transfer pc,h.counter,h.done,h.future,h.outside,h.indices,h.reals⟩

theorem header_data {initial s : MachineState} (h : HeaderOutput initial s) : LoopData initial s 0 :=by
  refine ⟨h.cache,h.counter,?_,?_,h.outside,h.indices,h.reals⟩
  · intro row hr
    omega
  · intro row hZero hr col hc
    have hIndex : initial.indices 0*row+col < initial.indices 0*initial.indices 0 :=by
      calc
        _ < initial.indices 0*row+initial.indices 0:=Nat.add_lt_add_left hc _
        _=initial.indices 0*(row+1):=by ring
        _ ≤ initial.indices 0*initial.indices 0:=Nat.mul_le_mul_left _ (by omega)
    exact h.zero _ hIndex

theorem LoopData.source_words {initial s : MachineState} {j : ℕ}
    (h : LoopData initial s j)
    (hSep : initial.indices 15+2*initial.indices 0 ≤ initial.indices 16)
    (i : ℕ) (hi : i < initial.indices 0) :
    readComplex s.memory (initial.indices 15) i=readComplex initial.memory (initial.indices 15) i :=
  span_read initial s (initial.indices 16) (initial.indices 0*initial.indices 0)
    (initial.indices 15) (initial.indices 0) h.outside (Or.inl hSep) i hi

theorem loop_data_next {initial s f : MachineState} {j : ℕ}
    (h : LoopData initial s j)
    (hSep : initial.indices 15+2*initial.indices 0 ≤ initial.indices 16)
    (hj : j < initial.indices 0) (ho : BodyOutput initial s f j) : LoopData initial f (j+1) :=by
  refine ⟨ho.cache,ho.counter,?_,?_,?_,?_,?_⟩
  · intro row hr col hc
    by_cases heq : row=j
    · subst row
      by_cases hcol : j ≤ col
      · rw [if_pos hcol]
        have hw:=ho.words (col-j) (by omega)
        have hShift:=row_read_written (initial.indices 0) (initial.indices 16) j col f.memory hcol
        exact hShift.symm.trans (hw.trans (h.source_words hSep (col-j) (by omega)))
      · rw [if_neg hcol]
        exact (row_frame_prefix _ _ _ s f ho.span col (by omega)).trans
          (h.future j (by omega) hj col hc)
    · exact (row_frame_other _ _ _ s f ho.span (by omega) row col hc heq).trans
        (h.done row (by omega) col hc)
  · intro row hrj hr col hc
    exact (row_frame_other _ _ _ s f ho.span (by omega) row col hc (by omega)).trans
      (h.future row (by omega) hr col hc)
  · intro addr hAddr
    exact (ho.span addr (row_frame_contained _ _ _ hj addr hAddr)).trans (h.outside addr hAddr)
  · intro i hi
    exact (ho.indices i hi).trans (h.indices i hi)
  · intro r hr
    exact (ho.reals r hr).trans (h.reals r hr)

end NLARootSeedToeplitzMachine
end
