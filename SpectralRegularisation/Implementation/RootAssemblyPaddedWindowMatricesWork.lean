module


public import SpectralRegularisation.Implementation.RootAssemblyPaddedWindowExecutionWork
public import SpectralRegularisation.Implementation.RootAssemblyWindowComplexBlocksWork
public import SpectralRegularisation.Implementation.RootAssemblyBasisMatrixFrameWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyBasisWrite
open DeterministicSpectralRegularisation NLAMatrixMemoryRefinement NLARootAssemblyPaddedBasis

theorem decoded_words (w:ℕ→ℝ) (base n:ℕ):readMatrix w base n=
    fun i j:Fin n=>entry w base n i.val j.val:=by
  funext i j
  rw [NLARootSeedDualRowsMeaning.readMatrix_entry]
  rfl

structure WindowConfig (s:MachineState) (n k stride row col:ℕ):Prop where
  dim:s.indices 150082=n
  order:s.indices 150144=k
  sourceStride:s.indices 150145=stride
  firstRow:s.indices 150146=row
  firstCol:s.indices 150147=col

/-- The actual zero-and-copy program crops a gathered full matrix to the
leading retained square and sets all other parent entries to zero. -/
theorem leading_at {m d n:ℕ} (s:MachineState) (config:WindowConfig s n m n 0 0)
    (q:Fin m ⊕ Fin d ≃ Fin n) (low:∀ i:Fin m,(q (.inl i)).val=i.val)
    (high:∀ i:Fin d,(q (.inr i)).val=m+i.val) (hm:m≤n)
    (room:s.indices 150148+m*(2*n)≤s.indices 150149):
    ∃ t f,execute padWindow t {s with pc:=0}=some f ∧ Halted padWindow f ∧
      t≤8*(n*n)+m*(12*m+16)+49 ∧ readMatrix f.memory (s.indices 150149) n=
        leading q (readMatrix s.memory (s.indices 150148) n) ∧
      (∀ j,j<s.indices 150149 ∨ s.indices 150149+2*(n*n)≤j → f.memory j=s.memory j) ∧
      (∀ j,47200≤j → f.indices j=s.indices j) ∧ (∀ j,9≤j → f.registers j=s.registers j):=by
  have routine:=pad_window s
  simp only [config.dim,config.order,config.sourceStride,config.firstRow,config.firstCol] at routine
  obtain ⟨t,f,ex,hf,time,words,frame,idx,reg⟩:=routine (by omega) (by omega) hm room
  refine ⟨_,_,ex,hf,time,?_,frame,idx,reg⟩
  rw [decoded_words,decoded_words]
  rw [config.dim] at words
  exact leading_from_words s.memory f.memory q low high words

/-- Starting at the retained dimension in both directions embeds the physical
child basis in the trailing parent square, with zeros elsewhere. -/
theorem child_at {m d n:ℕ} (s:MachineState) (config:WindowConfig s n d d m m)
    (q:Fin m ⊕ Fin d ≃ Fin n) (low:∀ i:Fin m,(q (.inl i)).val=i.val)
    (high:∀ i:Fin d,(q (.inr i)).val=m+i.val) (size:m+d=n)
    (room:s.indices 150148+d*(2*d)≤s.indices 150149):
    ∃ t f,execute padWindow t {s with pc:=0}=some f ∧ Halted padWindow f ∧
      t≤8*(n*n)+d*(12*d+16)+49 ∧ readMatrix f.memory (s.indices 150149) n=
        trailing q (readMatrix s.memory (s.indices 150148) d) ∧
      (∀ j,j<s.indices 150149 ∨ s.indices 150149+2*(n*n)≤j → f.memory j=s.memory j) ∧
      (∀ j,47200≤j → f.indices j=s.indices j) ∧ (∀ j,9≤j → f.registers j=s.registers j):=by
  have routine:=pad_window s
  simp only [config.dim,config.order,config.sourceStride,config.firstRow,config.firstCol] at routine
  obtain ⟨t,f,ex,hf,time,words,frame,idx,reg⟩:=routine (by omega) (by omega) (le_refl d) room
  refine ⟨_,_,ex,hf,time,?_,frame,idx,reg⟩
  rw [decoded_words,decoded_words]
  rw [config.dim] at words
  exact trailing_from_words s.memory f.memory q low high size words

end NLARootAssemblyBasisWrite
end
