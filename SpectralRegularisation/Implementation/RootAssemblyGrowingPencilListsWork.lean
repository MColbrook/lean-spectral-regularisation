module

public import SpectralRegularisation.Implementation.RootAssemblyGrowingRectangularAdjointWork
public import SpectralRegularisation.Implementation.RootBatchPencilFromLogWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace NLARootBatch.FactoredPerturbation
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
  NLARootBatch.Log NLARootBatch.Log.Pack NLAFFTClientReferenceCauchyPencilCharpolyValues NLAFFTClientCauchyDenseCanonicalData

def readPencil:List Assignment:=[.literal 184099 0,.add 184000 50100 184099,.add 184001 50101 184099,
  .add 184002 50105 184099,.add 184003 50104 184099,.add 184004 50103 184099,.add 184010 50105 184099,
  .add 184100 50101 184099,.add 184101 50100 184099,.add 184102 50104 184099,.add 31 50108 184099]
def prepareBothLists:=sequenceProgram (program readPencil) freshAdjoint

theorem prepare_both_lists {n k nodes K L R x y F:ℕ} (s:MachineState) (pc:s.pc=0)
    (p:PencilPorts n k nodes K L R x y F s):
    ∃ t f,execute prepareBothLists t s=some f ∧ Halted prepareBothLists f ∧
      t≤NLALocalIterationLowAdjointProgram.clock k n+28 ∧
      f.indices 184000=n ∧ f.indices 184001=k ∧ f.indices 184004=K ∧ f.indices 184010=R ∧
      f.indices 184103=adjointDest F k n ∧ f.indices 31=adjointEnd F k n ∧
      rawMatrix f.memory (f.indices 184103) n k=(rawMatrix s.memory L k n)ᴴ ∧
      R+2*(n*k)≤f.indices 31 ∧ f.indices 184103+2*(n*k)≤f.indices 31 ∧
      (∀ z,z<F → f.memory z=s.memory z) ∧
      (∀ i:ℕ,184200 ≤ i → f.indices i=s.indices i):=by
  let a:=run readPencil s
  let a0:MachineState:={a with pc:=0}
  have dims: a0.indices 184000=n ∧ a0.indices 184001=k ∧ a0.indices 184004=K ∧ a0.indices 184010=R ∧
      a0.indices 184100=k ∧ a0.indices 184101=n ∧ a0.indices 184102=L ∧ a0.indices 31=F:=by
    simp [a0,a,readPencil,run,applyAssignment,destination,value,Function.update,p.dim,p.rank,p.right,p.left,p.weight,p.arena]
  obtain ⟨nn,kk,ww,rr,nr,nc,ns,ff⟩:=dims
  have mem:a0.memory=s.memory:=run_memory _ _
  obtain ⟨v,g,ex,hg,time,addr,top,factor,old,keep⟩:=fresh_adjoint a0 rfl
    (by rw [nr,nc,ns,ff];simpa [Nat.mul_assoc] using p.leftLive)
  rw [nr,nc,ns,mem] at factor
  rw [nr,nc,ff] at addr top
  rw [nr,nc] at time
  have circ:F≤adjointEnd F k n:=by unfold adjointEnd adjointDest;omega
  have go:=program_correct readPencil s pc
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go.1 go.2.1 ex,halted_sequence _ _ _ hg,?_,
    (keep _ (by decide) (by decide)).trans nn,(keep _ (by decide) (by decide)).trans kk,
    (keep _ (by decide) (by decide)).trans ww,(keep _ (by decide) (by decide)).trans rr,addr,top,factor,?_,?_,?_,?_⟩
  · change 11+1+v≤_;omega
  · change R+2*(n*k)≤g.indices 31;rw [top];apply LE.le.trans _ circ;simpa [Nat.mul_assoc] using p.rightLive
  · change g.indices 184103+2*(n*k)≤g.indices 31;rw [addr,top];unfold adjointEnd;ring_nf;exact le_rfl
  · intro z hz;exact (old z (ff ▸ hz)).trans (congrFun mem z)
  · intro i hi
    apply (keep _ (by omega) (by simp [adjointArgs,destination];omega)).trans
    change (run readPencil s).indices i=s.indices i
    apply run_index_outside;intro a' ha;have cut:i∉readPencil.map destination:=by simp [readPencil,destination];omega
    exact fun eq=>cut (List.mem_map.mpr ⟨a',ha,eq.symm⟩)
end NLARootBatch.FactoredPerturbation
end
