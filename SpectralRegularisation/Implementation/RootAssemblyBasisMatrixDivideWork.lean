module


public import SpectralRegularisation.Implementation.RootAssemblyPaddedArrayDivisionWork
public import SpectralRegularisation.Implementation.RootAssemblyBasisMatrixFrameWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyBasisWrite
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLAMatrixMemoryRefinement NLARootAssemblyPaddedBasis

def divisionArgs (p q d:ℕ):List Assignment:=[.literal 40 0,.mul 0 150082 150082,
  .add 15 p 40,.add 16 q 40,.add 17 d 40]
def divideAt (p q d:ℕ):=sequenceProgram (program (divisionArgs p q d)) NLAComplexQuotientArrayProgram.arrayProgram

theorem square_words_eq (w:ℕ→ℝ) (a n:ℕ):squareWords w a n=readMatrix w a n:=by
  funext i j
  rw [NLARootSeedDualRowsMeaning.readMatrix_entry]
  rfl

theorem divide_at (p q d n:ℕ) (s:MachineState) (pHi:47200≤p) (qHi:47200≤q) (dHi:47200≤d)
    (dimension:s.indices 150082=n) (hn:0<n) (eigen:Fin n→ℂ) (separated:Function.Injective eigen)
    (divisor:readMatrix s.memory (s.indices q) n=squareDivisor eigen)
    (rp:s.indices p+2*(n*n)≤s.indices d) (rq:s.indices q+2*(n*n)≤s.indices d):
    ∃ t f,execute (divideAt p q d) t {s with pc:=0}=some f ∧ Halted (divideAt p q d) f ∧
      t≤31*(n*n)+15 ∧ readMatrix f.memory (s.indices d) n=
        (fun i j=>readMatrix s.memory (s.indices p) n i j/squareDivisor eigen i j) ∧
      (∀ j,j<s.indices d ∨ s.indices d+2*(n*n)≤j → f.memory j=s.memory j) ∧
      (∀ j,47200≤j → f.indices j=s.indices j) ∧ (∀ j,8≤j → f.registers j=s.registers j):=by
  let g:=run (divisionArgs p q d) {s with pc:=0}
  have cfg:=program_correct (divisionArgs p q d) {s with pc:=0} rfl
  have data:g.indices 0=n*n ∧ g.indices 15=s.indices p ∧ g.indices 16=s.indices q ∧ g.indices 17=s.indices d:=by
    simp [g,divisionArgs,run,applyAssignment,destination,value,Function.update_apply,dimension]
    all_goals first | omega | (split_ifs <;> omega)
  have gm:g.memory=s.memory:=run_memory _ _
  have gr:g.registers=s.registers:=run_reals _ _
  have hB:squareWords g.memory (s.indices q) n=squareDivisor eigen:=by rw [square_words_eq,gm,divisor]
  obtain ⟨t,f,ex,hf,time,mat,frame,idx,reg⟩:=square_array_division n (s.indices p) (s.indices q) (s.indices d)
    hn g eigen separated hB (Or.inl rp) (Or.inl rq) data.1 data.2.1 data.2.2.1 data.2.2.2
  have both:=execute_sequence _ _ {s with pc:=0} g f _ _ cfg.1 cfg.2.1 ex
  refine ⟨_,_,both,halted_sequence _ _ _ hf,?_,?_,fun j hj=>(frame j hj).trans (congrFun gm _),?_,?_⟩
  · have size:(divisionArgs p q d).length=5:=rfl
    change (divisionArgs p q d).length+1+t≤31*(n*n)+15
    omega
  · funext i j
    change readMatrix f.memory (s.indices d) n i j=_
    simpa only [square_words_eq,gm] using mat i j
  · intro j hj
    have unchanged:g.indices j=s.indices j:=by apply run_index_outside;simp [divisionArgs,destination];omega
    exact (idx j (by omega)).trans unchanged
  · intro j hj
    exact (reg j hj).trans (congrFun gr _)

end NLARootAssemblyBasisWrite
end
