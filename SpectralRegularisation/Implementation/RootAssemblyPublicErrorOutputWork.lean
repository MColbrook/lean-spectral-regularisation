module


public import SpectralRegularisation.Implementation.RootAssemblyProtectedResultWork
public import SpectralRegularisation.Implementation.RootAssemblyPublicErrorLoopWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyPublicError
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLAMatrixMemoryRefinement

def parentSlot:ℕ:=NLALiteralMemoryShift.bank (NLARootAssemblyPrivateArena.bank 0 150122)

def errorArgs : List Assignment := [
  .literal 203 0,.literal 202 2,.literal 206 1,.literal 205 4,
  .mul 204 30 30,.mul 204 202 204,.mul 201 205 parentSlot,
  .add 201 201 0,.add 201 201 0]

def storeError:=sequenceProgram (program errorArgs) errorLoop

theorem error_args_ready (s:MachineState):
    let g:=run errorArgs {s with pc:=0}
    g.indices 201=s.indices 0+s.indices 0+4*s.indices parentSlot ∧ g.indices 202=2 ∧
    g.indices 203=0 ∧ g.indices 204=2*(s.indices 30*s.indices 30) ∧ g.indices 205=4 ∧ g.indices 206=1 :=by
  simp [errorArgs,run,applyAssignment,destination,value,parentSlot,NLALiteralMemoryShift.bank,NLARootAssemblyPrivateArena.bank];omega

/-- Write the exact matrix difference to the perturbation component of
the frozen output decoder. Computation reads the original literal A from
its protected prefix and the stored parent matrix through its actual stride. -/
theorem error_output (n:ℕ) (A M:CMatrix n) (s:MachineState)
    (dim:s.indices 30=n) (len:s.indices 0=NLALiteralInputCopy.length n)
    (original:readMatrix s.memory 2 n=A)
    (stored : readMatrix (fun j=>s.memory (s.indices 0+s.indices 0+4*(s.indices parentSlot+j))) 0 n=M) :
    ∃ t f,execute storeError t {s with pc:=0}=some f ∧ Halted storeError f ∧ t≤16*(n*n)+11 ∧
      (decodeOutput n f.memory).perturbation=M-A ∧ ∀ j,2*(n*n)≤j → f.memory j=s.memory j := by
  let g:=run errorArgs {s with pc:=0}
  obtain ⟨ptr,a,zero,count,four,one⟩:=error_args_ready s
  rw [dim] at count
  change g.indices 204=2*(n*n) at count
  have cfg:=program_correct errorArgs {s with pc:=0} rfl
  have gm:g.memory=s.memory:=run_memory errorArgs {s with pc:=0}
  have space:g.indices 204≤g.indices 201:=by
    rw [count,ptr,len]
    unfold NLALiteralInputCopy.length;omega
  obtain ⟨f,ex,halt,data,frame,_⟩:=write_error_words g zero a one four space
  have both:=execute_sequence (program errorArgs) errorLoop {s with pc:=0} g f _ _ cfg.1 cfg.2.1 ex
  refine ⟨_,_,both,halted_sequence _ _ _ halt,?_,?_,?_⟩
  · have size:errorArgs.length=9:=rfl
    change errorArgs.length+1+(8*g.indices 204+1)≤16*(n*n)+11
    rw [size,count];omega
  · ext i j
    let atWord:=2*(i.val*n+j.val)
    have hi:=i.isLt
    have hj:=j.isLt
    have size:=NLAMatrixMemoryRefinement.rowMajor_lt n i j hi hj
    rw [Nat.mul_comm n i.val] at size
    have rwrd (b:ℕ) (hb:b<2):f.memory (atWord+b)=
        s.memory (s.indices 0+s.indices 0+4*(s.indices parentSlot+(atWord+b)))-s.memory (2+(atWord+b)):=by
      have z:=data (atWord+b) (by change _<g.indices 204;rw [count];dsimp [atWord];omega)
      rw [gm,ptr] at z
      simpa only [Nat.mul_add,Nat.add_assoc] using z
    have orig:=congrFun (congrFun original i) j
    have mat:=congrFun (congrFun stored i) j
    rw [NLARootSeedDualRowsMeaning.readMatrix_entry] at orig mat
    change DeterministicSpectralRegularisation.readComplex f.memory 0 (i.val*n+j.val)=M i j-A i j
    rw [←mat,←orig]
    apply Complex.ext
    · simpa [DeterministicSpectralRegularisation.readComplex,NLAPolynomialDegree.readComplex,atWord] using rwrd 0 (by decide)
    · simpa [DeterministicSpectralRegularisation.readComplex,NLAPolynomialDegree.readComplex,atWord,Nat.add_assoc] using rwrd 1 (by decide)
  · intro j hj
    exact (frame j (by change g.indices 204≤j;rwa [count])).trans (congrFun gm j)

end NLARootAssemblyPublicError
end
