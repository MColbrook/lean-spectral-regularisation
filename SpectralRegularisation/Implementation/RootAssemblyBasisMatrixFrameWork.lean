module


public import SpectralRegularisation.Implementation.RootAssemblyBasisMatrixProductWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyBasisWrite
open DeterministicSpectralRegularisation Matrix NLANaturalIndexCode NLABalancedRecoveryStageSequence NLAMatrixMemoryRefinement NLARootSeedOrdinaryMatrixProduct NLAOrdinaryRectangularProductProgram

/-- Multiply two square complex matrices stored at three specified high
index words. All index words from 47200 upwards and memory outside the
destination matrix are preserved, so several such calls can be sequenced. -/
theorem square_real_frame (p q r:ℕ) (s:MachineState) (pHi:47200≤p) (qHi:47200≤q) (rHi:47200≤r)
    (rp:s.indices p+2*(s.indices 150082*s.indices 150082)≤s.indices r)
    (rq:s.indices q+2*(s.indices 150082*s.indices 150082)≤s.indices r):
    let n:=s.indices 150082
    let a:=s.indices r
    ∃ f,execute (product p q r) (7+clock n n) {s with pc:=0}=some f ∧ Halted (product p q r) f ∧
        readMatrix f.memory a n=readMatrix s.memory (s.indices p) n*readMatrix s.memory (s.indices q) n ∧
        (∀ j,j<a ∨ a+2*(n*n)≤j → f.memory j=s.memory j) ∧ (∀ j,47200≤j → f.indices j=s.indices j) ∧ (∀ j,8≤j → f.registers j=s.registers j):=by
  intro n a
  let g:=run (productArgs p q r) {s with pc:=0}
  have ready:g.indices 47000=n ∧ g.indices 47001=n ∧ g.indices 47002=s.indices p ∧ g.indices 47003=s.indices q ∧ g.indices 47004=a:=by
    simp [g,n,a,productArgs,run,applyAssignment,destination,value,Function.update_apply]
    split_ifs <;> omega
  obtain ⟨de,ne,le,ri,ou⟩:=ready
  have cfg:=program_correct (productArgs p q r) {s with pc:=0} rfl
  have gm:g.memory=s.memory:=run_memory _ _
  obtain ⟨f,ef,hf,_,_,_,_,mat,fr,keep,re⟩:=squareProgram_correct n (s.indices p) (s.indices q) a {g with pc:=0}
    rfl de ne le ri ou rp rq
  have both:=execute_sequence (program (productArgs p q r)) matrixProgram {s with pc:=0} g f _ _ cfg.1 cfg.2.1 ef
  refine ⟨_,both,halted_sequence _ _ _ hf,?_,?_,?_,?_⟩
  · change readMatrix f.memory a n=_
    simpa only [gm] using mat
  · exact fun j hj=>(fr j hj).trans (congrFun gm j)
  · intro j hj
    have gg:g.indices j=s.indices j:=by apply run_index_outside;simp [productArgs,destination];omega
    exact (keep j hj).trans gg
  · intro j hj;exact (re j hj).trans (congrFun (run_reals (productArgs p q r) {s with pc:=0}) j)

end NLARootAssemblyBasisWrite
end
