module

public import SpectralRegularisation.Implementation.RootAssemblyMomentGramCacheProductWork
public import SpectralRegularisation.Implementation.RootBatchPencilRecordBankWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.Packed
  NLANodewiseQuotient NLAStridedRowCopyProgram NLAStridedRowCopyExecution

def gramGatherArgs : List Assignment := [.literal 186209 0,.literal 186208 5,.literal 186207 8,
  .add 0 186200 186209,.add 1 186200 186209,.mul 2 186200 186208,.add 3 186200 186209,
  .mul 15 186200 186207,.add 15 15 186214,.add 16 186215 186209]
def gatherGram:=sequenceProgram (program gramGatherArgs) rowCopyProgram

/-- All measured packed calls have the same output stride. Gather their results in ordinary contiguous column-major order. -/
theorem gather_gram_columns (s:MachineState) (pc:s.pc=0) (n b cache scratch:ℕ) (R:ℕ→ℕ→ℂ)
    (dim:s.indices 186200=n) (fromS:s.indices 186214=scratch) (toG:s.indices 186215=cache)
    (sep:cache+2*(n*n)≤scratch) (live:scratch+10*n*n≤s.indices 31)
    (err:∀ j<n,∀ i<n,‖complexWord s.memory (scratch+10*n*j+8*n+2*i)-gramEntry R n i j‖≤16*rowTolerance n b):
    ∃ t f,execute gatherGram t s=some f ∧ Halted gatherGram f ∧ t≤n*(12*n+16)+36 ∧
      (∀ j<n,∀ i<n,‖NLAPolynomialDegree.readComplex f.memory cache (j*n+i)-gramEntry R n i j‖≤16*rowTolerance n b) ∧
      (∀ x,x<cache → f.memory x=s.memory x) ∧ f.indices 31=s.indices 31 ∧
      (∀ i : ℕ, 178000 ≤ i → i∉[186207,186208,186209] → f.indices i=s.indices i) ∧
      (∀ i : ℕ, 178000 ≤ i → f.registers i=s.registers i):=by
  let a:=run gramGatherArgs s
  let c:MachineState:={a with pc:=0}
  have ports:c.indices 0=n ∧ c.indices 1=n ∧ c.indices 2=5*n ∧ c.indices 3=n ∧
       c.indices 15=scratch+8*n ∧ c.indices 16=cache:=by
    simp [c,a,run,gramGatherArgs,applyAssignment,destination,value,dim,fromS,toG,Nat.mul_comm,Nat.add_comm]
  obtain ⟨N,M,SS,DS,F,T⟩:=ports
  have gap:cache+n*(2*n)≤scratch+8*n:=by nlinarith
  obtain ⟨t,f,ex,halt,_,cost,copied,_,_,_,_,mem,ix,reg⟩:=
    rowCopyProgram_correct n n (5*n) n (scratch+8*n) cache c rfl N M SS DS F T (by omega) le_rfl (Or.inr gap)
  obtain ⟨step,hh,_⟩:=program_correct gramGatherArgs s pc
  have old:c.memory=s.memory:=run_memory _ _
  have top:f.indices 31=c.indices 31:=execute_keeps_index _ _ _ _ _ (by unfold programKeepsIndex;decide +kernel) ex
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ step hh ex,halted_sequence _ _ _ halt,?_,?_,?_,top.trans ?_,?_,?_⟩
  · change 10+1+t≤_;omega
  · intro j hj i hi
    change ‖NLAPolynomialDegree.readComplex f.memory cache (j*n+i)-_‖≤_
    have e:=NLARootBatch.Log.copied_complex copied (⟨j,hj⟩:Fin n) (⟨i,hi⟩:Fin n)
    change NLAPolynomialDegree.readComplex f.memory cache (j*n+i)=
      NLAPolynomialDegree.readComplex c.memory (scratch+8*n) (j*(5*n)+i) at e
    rw [e,old]
    have address:scratch+8*n+2*(j*(5*n)+i)=scratch+10*n*j+8*n+2*i:=by ring
    change ‖complexWord s.memory (scratch+8*n+2*(j*(5*n)+i))-_‖≤_
    rw [address];exact err j hj i hi
  · intro x hx;exact (mem x (Or.inl hx)).trans (congrFun old x)
  · simp [c,a,run,gramGatherArgs,applyAssignment,destination,value]
  · intro i hi h
    apply (ix i (by omega)).trans
    change (run gramGatherArgs s).indices i=s.indices i
    apply run_index_outside;intro z hz hz'
    have out:i∉gramGatherArgs.map destination:=by simp [gramGatherArgs,destination] at h ⊢;omega
    exact out (List.mem_map.mpr ⟨z,hz,hz'.symm⟩)
  · intro i hi;exact (reg i (by omega)).trans (congrFun (run_reals gramGatherArgs s) i)
end NLARootBatch.MomentConstruction
end
