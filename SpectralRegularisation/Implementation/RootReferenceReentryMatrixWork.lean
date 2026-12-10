module

public import SpectralRegularisation.Implementation.RootReferenceReentryWordsWork
public import SpectralRegularisation.Implementation.RootInitialCandidateFramesWork
public import SpectralRegularisation.Implementation.RealWordAddRectWork
public import SpectralRegularisation.Implementation.RootChargedChainEndpointWork

@[expose] public section

/-! Materialize the corrected current matrix without overwriting either
input, then install physical B, X, W, eigenvalues and the old nominal
error proxy. The cost includes argument setup and both returns. -/
noncomputable section
set_option autoImplicit false
namespace NLARootReferenceContinuation
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
  NLARootGeneralAuxiliaryProduct NLARootReferenceSavedPointers NLARootInitialCandidateFrames
  NLAFFTClientCauchyDenseCanonicalData NLAFFTClientStoredCandidatePrefix NLAUniformMatrixScheduler
  NLAMatrixMemoryRefinement

def reentryStages (p : Program) : List Program :=
  [program (addArgs p),NLARealWordAdd.addProgram,program (installArgs p)]

def reentrySize (p : Program) := ((reentryStages p).map List.length).sum

def reentryProgram (p : Program) := chainCode (reentryStages p) 0 (reentrySize p)++[.halt]

theorem reentry_end (p : Program) (s : MachineState) (pc : s.pc=reentrySize p) : Halted (reentryProgram p) s := by
  have h:=instruction_at_prefix (chainCode (reentryStages p) 0 (reentrySize p)) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,reentryProgram,reentrySize,pc] using h

theorem install_reference (p : Program) (a : MachineState) (n : ℕ) (dim : a.indices 129000=n)
    (trial : a.indices (base p)+2*n*n≤bank a 54) (corr : bank a 53+2*n*n≤bank a 54) :
    ∃ (t : ℕ) (f : MachineState),execute (reentryProgram p) t {a with pc:=0}=some f ∧ Halted (reentryProgram p) f ∧
      t≤24+18*n*n ∧ Prefix (bank a 54) a f ∧ f.indices 0=n ∧ f.indices 31=bank a 54+2*n*n ∧
      f.indices 120001=bank a 54 ∧ f.indices 120002=a.indices 129011 ∧ f.indices 120003=bank a 45 ∧
      f.indices 120004=a.indices 129007 ∧ f.indices 118000=a.indices (base p+1) ∧
      rawMatrix f.memory (f.indices 120001) n n=rawMatrix a.memory (a.indices (base p)) n n+
        rawMatrix a.memory (bank a 53) n n := by
  let b:=run (addArgs p) {a with pc:=0}
  have hs:=program_correct (addArgs p) {a with pc:=0} rfl
  obtain ⟨count,left,right,out,high⟩:=add_words p {a with pc:=0}
  change b.indices 0=2*a.indices 129000*a.indices 129000 at count
  rw [dim] at count
  obtain ⟨k,c,ex,hc,_,ck,mat,mem,m0,keep,_⟩:=NLARealWordAddRect.addProgram_rectangular_correct
    n n (a.indices (base p)) (bank a 53) (bank a 54) {b with pc:=0} rfl count left right out (Or.inr trial) (Or.inr corr)
  let d:=run (installArgs p) {c with pc:=0}
  have he:=program_correct (installArgs p) {c with pc:=0} rfl
  let total:=6+1+(k+1+(8+1+0))
  have tr : ChainExecution (reentryStages p) {a with pc:=0} total d :=
    .cons _ _ _ b d 6 _ hs.1 hs.2.1 (.cons _ _ b c d k _ ex hc
      (.cons _ [] c d d 8 0 he.1 he.2.1 (.nil d)))
  have runAll:=NLARootChargedChainEndpoint.chain_executes (reentryStages p) (reentrySize p) (by simp [reentryStages])
    {a with pc:=0} d total rfl (by exact tr)
  let f:={d with pc:=reentrySize p}
  have frame (i : ℕ) (lo : 128000 ≤ i) : c.indices i=a.indices i:=(keep i (by omega)).trans (high i lo)
  obtain ⟨B,X,W,q,E,fr,dn⟩:=install_words p {c with pc:=0}
  have top : bank c 54=bank a 54:=frame _ (by decide)
  have inv : bank c 45=bank a 45:=frame _ (by decide)
  have proxy : c.indices (base p+1)=a.indices (base p+1):=frame _ (by have := low_base p;omega)
  have am : b.memory=a.memory:=run_memory _ _
  have dm : d.memory=c.memory:=run_memory _ _
  have matrix : rawMatrix c.memory (bank a 54) n n=
      rawMatrix a.memory (a.indices (base p)) n n+rawMatrix a.memory (bank a 53) n n := by
    simpa only [raw_readRect,am] using mat
  have addr : f.indices 120001=bank a 54:=B.trans top
  refine ⟨total,f,runAll,reentry_end p f rfl,?_,?_,dn.trans ((frame _ (by decide)).trans dim),?_,
    addr,X.trans (frame _ (by decide)),W.trans inv,q.trans (frame _ (by decide)),E.trans proxy,?_⟩
  · dsimp only [total];omega
  · intro x hx;exact (congrFun dm x).trans ((mem x (Or.inl hx)).trans (congrFun am x))
  · exact fr.trans (congrArg₂ Nat.add top m0)
  · change rawMatrix d.memory (f.indices 120001) n n=_
    rw [dm,addr];exact matrix

end NLARootReferenceContinuation
end
