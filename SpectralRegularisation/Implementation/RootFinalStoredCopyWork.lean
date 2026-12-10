module

public import SpectralRegularisation.Implementation.RootFinalStoredLayoutWork

@[expose] public section

/-! Copying the contiguous high output block to address zero. These
lemmas relate actual word copies to the four precise Challenge fields. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFinalStoredOutput
open Matrix DeterministicSpectralRegularisation NLARootFinalAssemblyArguments NLARootFinalAssemblyBackendStages
  NLAMatrixMemoryRefinement NLARootFinalAssemblyViews

def copyProgram (k a d : ℕ) : Program := configuredProgram (copyArguments k a d) copyWordsProgram

structure CopyResult (p : Program) (count src dst : ℕ) (s f : MachineState) (t : ℕ) : Prop where
  run : execute p t s=some f
  halt : Halted p f
  clock : t ≤ 4+(6*count+6)
  values : ∀ j < count, f.memory (dst+j)=s.memory (src+j)
  outside : ∀ x, x < dst ∨ dst+count ≤ x → f.memory x=s.memory x
  indices : ∀ i, 50000 ≤ i → f.indices i=s.indices i

theorem copy_call {g : Layout} (s : MachineState) (pc : s.pc=0) (b : Book g s)
    (k a d : ℕ) (hk : 50000 ≤ k) (ha : 50000 ≤ a) (hd : 50000 ≤ d)
    (sep : s.indices d+s.indices k ≤ s.indices a ∨ s.indices a+s.indices k ≤ s.indices d) :
    ∃ t f,CopyResult (copyProgram k a d) (s.indices k) (s.indices a) (s.indices d) s f t := by
  obtain ⟨t,f,ex,hh,ct,words,mem,idx⟩:=copy_with_arguments (copyArguments k a d)
    (s.indices k) (s.indices a) (s.indices d) s pc (copy_arguments_values k a d hk ha hd s b.zero)
    (copy_arguments_destinations _ _ _) sep
  exact ⟨t,f,ex,hh,ct,words,mem,idx⟩

theorem decoded_copy (g : Layout) (fromMem toMem : ℕ→ℝ)
    (h : ∀ j < g.count, toMem (0+j)=fromMem (g.front+j)) :
    (decodeOutput g.n toMem).perturbation=readMatrix fromMem g.front g.n ∧
    (decodeOutput g.n toMem).eigenvalues=(fun i : Fin g.n=>readComplex fromMem g.zHigh i.val) ∧
    (decodeOutput g.n toMem).eigenbasis=readMatrix fromMem g.xHigh g.n ∧
    (decodeOutput g.n toMem).inverseEigenbasis=readMatrix fromMem g.wHigh g.n := by
  have part (offset len : ℕ) (fit : offset+len ≤ g.count) :
      ∀ j < len, toMem (offset+j)=fromMem ((g.front+offset)+j) := by
    intro j hj
    simpa only [Nat.zero_add,Nat.add_assoc] using h (offset+j) (by omega)
  rw [decode_perturbation,decode_eigenvalues,decode_eigenbasis,decode_inverse]
  have z : g.front+2*g.n*g.n=g.zHigh:=rfl
  have x : g.front+(2*g.n*g.n+2*g.n)=g.xHigh:=by dsimp [Layout.xHigh,Layout.zHigh,Layout.vector,Layout.square];omega
  have w : g.front+(4*g.n*g.n+2*g.n)=g.wHigh:=by dsimp [Layout.wHigh,Layout.xHigh,Layout.zHigh,Layout.vector,Layout.square];simp only [Nat.mul_assoc];omega
  have fits : 0+2*g.n*g.n ≤ g.count ∧ 2*g.n*g.n+2*g.n ≤ g.count ∧
      (2*g.n*g.n+2*g.n)+2*g.n*g.n ≤ g.count ∧ (4*g.n*g.n+2*g.n)+2*g.n*g.n ≤ g.count := by
    simp only [Layout.count,Nat.mul_assoc];omega
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [Nat.add_zero] using readMatrix_of_words g.n (g.front+0) 0 fromMem toMem (part 0 _ fits.1)
  · rw [←z];exact readVector_of_words _ _ _ _ _ (part _ _ fits.2.1)
  · rw [←x];exact readMatrix_of_words _ _ _ _ _ (part _ _ fits.2.2.1)
  · rw [←w];exact readMatrix_of_words _ _ _ _ _ (part _ _ fits.2.2.2)

end NLARootFinalStoredOutput
end
