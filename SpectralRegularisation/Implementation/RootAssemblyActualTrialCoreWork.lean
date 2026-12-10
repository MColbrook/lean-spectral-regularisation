module

public import SpectralRegularisation.Implementation.RootAssemblyGrowingRectangularProductWork
public import SpectralRegularisation.Implementation.RootAssemblyGrowingRectangularAdjointWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 15000
namespace NLARootBatch.ActualTrial
open NLAGeneralRectangularProductRoot NLAGeneralRectangularProductProgram NLAGeneralRectangularProductWords
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
  NLAFFTClientCauchyDenseCanonicalData NLARootBatch.FactoredPerturbation
def coreHeader : List Assignment := [.literal 193035 0,
  .add 184200 180000 193035,.add 184201 181211 193035,.add 184202 181210 193035,
  .add 184203 181212 193035,.add 184204 187173 193035]
def coreProgram := sequenceProgram (program coreHeader) freshProduct
theorem compute_core {n r l : ℕ} (a : MachineState) (pc : a.pc=0)
    (order : a.indices 180000=n) (rnk : a.indices 181210=r) (width : a.indices 181211=l)
    (qspan : a.indices 181212+2*n*r≤a.indices 31) (fspan : a.indices 187173+2*r*l≤a.indices 31) :
    ∃ t f, execute coreProgram t a=some f ∧ Halted coreProgram f ∧
      t=clock n l r+19 ∧ f.indices 184205=a.indices 31 ∧
      f.indices 31=a.indices 31+2*n*l ∧
      rawMatrix f.memory (a.indices 31) n l=rawMatrix a.memory (a.indices 181212) n r * rawMatrix a.memory (a.indices 187173) r l ∧
      (∀ (z : ℕ), z < a.indices 31 → f.memory z=a.memory z) ∧
      ∀ (i : ℕ), 120000 ≤ i →  i∉[184200,184201,184202,184203,184204,184205,184209,193035] → f.indices i=a.indices i := by
  let b:=run coreHeader a
  have ports : b.indices 184200=n ∧ b.indices 184201=l ∧ b.indices 184202=r ∧
      b.indices 184203=a.indices 181212 ∧ b.indices 184204=a.indices 187173 ∧ b.indices 31=a.indices 31 := by
    simp [b,coreHeader,run,applyAssignment,destination,value,Function.update,order,rnk,width]
  obtain ⟨nn,ll,rr,qq,ff,fr⟩:=ports
  have bm:b.memory=a.memory:=run_memory _ _
  have qs:b.indices 184203+2*b.indices 184200*b.indices 184202≤b.indices 31:=by simpa only [qq,nn,rr,fr] using qspan
  have fs:b.indices 184204+2*b.indices 184202*b.indices 184201≤b.indices 31:=by simpa only [ff,rr,ll,fr] using fspan
  obtain ⟨t,f,ex,hf,cost,out,top,prod,mem,idx⟩:=fresh_product ({b with pc:=0}) rfl qs fs
  change t=clock (b.indices 184200) (b.indices 184201) (b.indices 184202)+12 at cost
  change rawMatrix f.memory (b.indices 31) (b.indices 184200) (b.indices 184201)=rawMatrix b.memory (b.indices 184203) _ _*rawMatrix b.memory (b.indices 184204) _ _ at prod
  obtain ⟨go,halt,_⟩:=program_correct coreHeader a pc
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go halt ex,halted_sequence _ _ _ hf,?_,out.trans fr,?_,?_,?_,?_⟩
  · change 6+1+t=_;rw [nn,ll,rr] at cost;omega
  · change f.indices 31=b.indices 31+2*b.indices 184200*b.indices 184201 at top
    change f.indices 31=a.indices 31+2*n*l
    simpa only [fr,nn,ll] using top
  · change rawMatrix f.memory (a.indices 31) n l=rawMatrix a.memory (a.indices 181212) n r * rawMatrix a.memory (a.indices 187173) r l
    cases nn;cases ll;cases rr
    simpa only [fr,qq,ff,bm] using prod
  · intro z hz;exact (mem z (fr.symm ▸ hz)).trans (congrFun bm z)
  · intro i hi skip
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at skip
    apply (idx i hi (by tauto) (by tauto)).trans
    change (run coreHeader a).indices i=a.indices i
    apply run_index_outside;intro e he
    simp only [coreHeader,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [destination] <;> tauto
end NLARootBatch.ActualTrial
end
