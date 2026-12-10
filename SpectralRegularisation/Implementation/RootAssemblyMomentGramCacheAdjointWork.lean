module

public import SpectralRegularisation.Implementation.RootBatchCachedConjugationWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace NLARootBatch.MomentConstruction
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLARootBatch.Packed
  NLAPolynomialDegree

def gramRBank (left:Bool):ℕ:=if left then 178111 else 178241
def gramAdjointArgs (left:Bool):List Assignment:=[.literal 186209 0,.literal 186208 2,
  .add 186200 180000 186209,.add 186201 (gramRBank left) 186209,.mul 133030 186200 186200,
  .add 133031 186201 186209,.add 133032 31 186209,.add 133023 31 186209,
  .add 133020 186200 186209,.add 133021 186200 186209,.add 133022 186200 186209,.literal 133024 0,
  .add 132702 186202 186209,.mul 186208 186208 133030,.add 31 31 186208]
def gramAdjoint (left:Bool):=sequenceProgram (program (gramAdjointArgs left)) conjugateCached

/-- A contiguous conjugation of the original column-major triangular bank
produces row-major Rᴴ, ready for one packed square-matrix preparation. -/
theorem conjugate_gram_operand (left:Bool) (s:MachineState) (pc:s.pc=0) (n b:ℕ)
    (dim:s.indices 180000=n) (bits:s.indices 186202=b)
    (live:s.indices (gramRBank left)+2*(n*n)≤s.indices 31):
    ∃ t f,execute (gramAdjoint left) t s=some f ∧ Halted (gramAdjoint left) f ∧ t≤49*(n*n)+55 ∧
      f.indices 133020=n ∧ f.indices 133021=n ∧ f.indices 133022=n ∧ f.indices 133024=0 ∧
      f.indices 133023=s.indices 31 ∧ f.indices 132702=b ∧ f.indices 31=s.indices 31+2*(n*n) ∧
      f.indices 186200=n ∧ f.indices 186201=s.indices (gramRBank left) ∧
      (∀ i<n,∀ j<n,NLAPolynomialDegree.readComplex f.memory (s.indices 31) (i*n+j)=star (NLAPolynomialDegree.readComplex s.memory (s.indices (gramRBank left)) (i*n+j))) ∧
      (∀ z,z<s.indices 31 → f.memory z=s.memory z) ∧
      (∀ r:ℕ,178000 ≤ r → r∉[186200,186201,186208,186209] → f.indices r=s.indices r) ∧
      (∀ r:ℕ,178000 ≤ r → f.registers r=s.registers r):=by
  let a:=run (gramAdjointArgs left) s
  let a0:MachineState:={a with pc:=0}
  have data:a0.indices 133030=n*n ∧ a0.indices 133031=s.indices (gramRBank left) ∧ a0.indices 133032=s.indices 31 ∧
      a0.indices 133020=n ∧ a0.indices 133021=n ∧ a0.indices 133022=n ∧ a0.indices 133024=0 ∧ a0.indices 133023=s.indices 31 ∧
      a0.indices 132702=b ∧ a0.indices 31=s.indices 31+2*(n*n) ∧ a0.indices 186200=n ∧ a0.indices 186201=s.indices (gramRBank left):=by
    cases left <;> simp [a0,a,gramAdjointArgs,gramRBank,run,applyAssignment,destination,value,Function.update,dim,bits]
  obtain ⟨nn,rp,adj,nd,height,width,zero,ptr,bb,top,nword,rword⟩:=data
  obtain ⟨u,g,ex,hg,time,words,mem,front,ix,reg⟩:=conjugate_cached_block a0 rfl
    (by rw [rp,nn,top];omega) (by rw [adj,nn,top])
  have old:a0.memory=s.memory:=run_memory _ _
  have go:=program_correct (gramAdjointArgs left) s pc
  rw [nn] at time
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go.1 go.2.1 ex,halted_sequence _ _ _ hg,?_,
    (ix _ (by decide)).trans nd,(ix _ (by decide)).trans height,(ix _ (by decide)).trans width,
    (ix _ (by decide)).trans zero,(ix _ (by decide)).trans ptr,(ix _ (by decide)).trans bb,front.trans top,
    (ix _ (by decide)).trans nword,(ix _ (by decide)).trans rword,?_,?_,?_,?_⟩
  · change 15+1+u≤_;omega
  · intro i hi j hj
    have endRow:=Nat.mul_le_mul_right n hi
    rw [Nat.succ_mul] at endRow
    have val:=words (i*n+j) (nn ▸ (show i*n+j<n*n by omega))
    change NLAPolynomialDegree.readComplex g.memory (s.indices 31) (i*n+j)=_
    rw [adj,rp,old] at val;exact val
  · intro x hx;exact (mem _ (top ▸ (show x<s.indices 31+2*(n*n) by omega)) (Or.inl (adj ▸ hx))).trans (congrFun old x)
  · intro r hi h
    apply (ix _ (by omega)).trans
    change (run (gramAdjointArgs left) s).indices r=s.indices r
    apply run_index_outside;intro x hx eq
    have outside:r∉(gramAdjointArgs left).map destination:=by simp [gramAdjointArgs,destination] at h ⊢;omega
    exact outside (List.mem_map.mpr ⟨x,hx,eq.symm⟩)
  · intro r hi;exact (reg _ (by omega)).trans (congrFun (run_reals (gramAdjointArgs left) s) r)
end NLARootBatch.MomentConstruction
end
