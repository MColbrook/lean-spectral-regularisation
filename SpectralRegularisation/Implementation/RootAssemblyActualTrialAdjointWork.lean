module

public import SpectralRegularisation.Implementation.RootAssemblyGrowingRectangularAdjointWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace NLARootBatch.ActualTrial
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
  NLAFFTClientCauchyDenseCanonicalData NLARootBatch.FactoredPerturbation
def sourceAdjointHeader : List Assignment := [.literal 193035 0,
  .add 184100 180000 193035,.add 184101 181211 193035,.add 184102 181213 193035]
def sourceAdjointProgram := sequenceProgram (program sourceAdjointHeader) freshAdjoint
theorem compute_source_adjoint {n l : ℕ} (a : MachineState) (pc : a.pc=0)
    (order : a.indices 180000=n) (width : a.indices 181211=l)
    (span : a.indices 181213+2*(n*l)≤a.indices 31) :
    ∃ t f, execute sourceAdjointProgram t a=some f ∧ Halted sourceAdjointProgram f ∧
      t≤NLALocalIterationLowAdjointProgram.clock n l+21 ∧ f.indices 184103=adjointDest (a.indices 31) n l ∧
      f.indices 31=adjointEnd (a.indices 31) n l ∧
      rawMatrix f.memory (f.indices 184103) l n=(rawMatrix a.memory (a.indices 181213) n l)ᴴ ∧
      (∀ (z : ℕ), z < a.indices 31 → f.memory z=a.memory z) ∧
      ∀ (i : ℕ), 120000 ≤ i →  (i < 184100 ∨ 184114 < i) → i≠193035 → f.indices i=a.indices i := by
  let b:=run sourceAdjointHeader a
  have p : b.indices 184100=n ∧ b.indices 184101=l ∧ b.indices 184102=a.indices 181213 ∧ b.indices 31=a.indices 31 := by
    simp [b,sourceAdjointHeader,run,applyAssignment,destination,value,Function.update,order,width]
  obtain ⟨nn,ll,ss,fr⟩:=p
  have bm:b.memory=a.memory:=run_memory _ _
  have sp:b.indices 184102+2*(b.indices 184100*b.indices 184101)≤b.indices 31:=by rwa [ss,nn,ll,fr]
  obtain ⟨t,f,ex,hf,cost,out,top,prod,mem,idx⟩:=fresh_adjoint ({b with pc:=0}) rfl sp
  change t≤NLALocalIterationLowAdjointProgram.clock (b.indices 184100) (b.indices 184101)+16 at cost
  change rawMatrix f.memory (f.indices 184103) (b.indices 184101) (b.indices 184100)=(rawMatrix b.memory (b.indices 184102) _ _)ᴴ at prod
  obtain ⟨go,halt,_⟩:=program_correct sourceAdjointHeader a pc
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go halt ex,halted_sequence _ _ _ hf,?_,?_,?_,?_,?_,?_⟩
  · change 4+1+t≤_;rw [nn,ll] at cost;omega
  · change f.indices 184103=adjointDest (b.indices 31) (b.indices 184100) (b.indices 184101) at out
    change f.indices 184103=adjointDest (a.indices 31) n l
    simpa only [fr,nn,ll] using out
  · change f.indices 31=adjointEnd (b.indices 31) (b.indices 184100) (b.indices 184101) at top
    change f.indices 31=adjointEnd (a.indices 31) n l
    simpa only [fr,nn,ll] using top
  · change rawMatrix f.memory (f.indices 184103) l n=(rawMatrix a.memory (a.indices 181213) n l)ᴴ
    cases nn;cases ll
    simpa only [ss,bm] using prod
  · intro z hz;exact (mem z (fr.symm ▸ hz)).trans (congrFun bm z)
  · intro i hi outside other
    apply (idx i hi (by simp [adjointArgs,destination];omega)).trans
    change (run sourceAdjointHeader a).indices i=a.indices i
    apply run_index_outside
    intro e he; simp only [sourceAdjointHeader,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl <;> simp only [destination] <;> omega
end NLARootBatch.ActualTrial
end
