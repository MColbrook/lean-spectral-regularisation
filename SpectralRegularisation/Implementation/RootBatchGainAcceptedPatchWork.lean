module

public import SpectralRegularisation.Implementation.RootBatchCachedAcceptedPatchWork
public import SpectralRegularisation.Implementation.RootBatchGeneralRecordedGainWork
public import SpectralRegularisation.Implementation.RootBatchGeneralCachedPhaseRelativeWork

@[expose] public section

/-! Reuses the physical program and proof of RootBatchGeneralRecordedGainWork while retaining the old characteristic-polynomial value at each reference pole. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log
open Matrix Polynomial DeterministicSpectralRegularisation NLARootLocalStagePotential NLAResolventTrueVectors
  NLAFFTClientReferenceCauchyPencilCharpolyValues NLAFFTClientReferenceCauchyPencilPairProgram
  NLAExternalUniformMatrixBackend NLABalancedRecoveryStageSequence NLARootBatch.Proxy NLARootBatch.Gather NLARootBatch.Packed
theorem gain_with_patch {r l k base lambda K L R x y top m : ℕ}
    (backend : UniformBackend) (p : Parameters) (D : SourceData p.n r l) (E : CMatrix p.n) (seed : Term p.n) (X W : CMatrix p.n) (wx : W*X=1) (s : MachineState)
    (pc : s.pc=0) (ports : PencilPorts p.n (k+1) lambda K L R x y top s) (norm : ∀ i,‖D.eigenvals i‖≤2)
    (rootWords : lambdaVector p.n lambda s.memory=D.eigenvals)
    (weightWords : smallMatrix (k+1) K s.memory=Matrix.diagonal (fun j=>(ledgerTerms seed base k s.memory j).t))
    (rowWords : leftMatrix p.n (k+1) L s.memory=fun i j=>(ledgerTerms seed base k s.memory i).b j)
    (colWords : rightMatrix p.n (k+1) R s.memory=fun i j=>(ledgerTerms seed base k s.memory j).a i)
    (xWord : lambdaVector p.n x s.memory=(inputTerm p.n s).a)
    (yWord : lambdaVector p.n y s.memory=(inputTerm p.n s).b)
    (dim : s.indices 130800=p.n) (nodeSaved : s.indices 131141=lambda)
    (current : currentMatrix (X*(Matrix.diagonal D.eigenvals+coord seed)*W) X W base k s.memory=D.B)
    (rad : s.registers 106180=p.radius)
    (span : InputSpan p.n top s) (past : recordBase p.n base k≤top) (book : s.indices 130801=base)
    (cnt : s.indices 130802=k) (away : SourcesAway p.n (recordBase p.n base k) s)
    (lu : ‖nominalLeft (inputTerm p.n s)-termLeft X (inputTerm p.n s)‖≤Gather.signEps p.n p.L)
    (rv : ‖nominalRight (inputTerm p.n s)-termRight W (inputTerm p.n s)‖≤Gather.signEps p.n p.L)
    (un : ‖termLeft X (inputTerm p.n s)‖≤1) (vn : ‖nominalRight (inputTerm p.n s)‖≤1/2)
    (sig : MachineState) (rawPtr nomPtr : Bool→ℕ) (sg : GainBank p D.B (proxyMatrix E base k s.memory) m sig rawPtr nomPtr)
    (M : Bool→ℕ→ℕ→ℤ) (cache : PairCache p.n (fieldBits p) (penaltyHeight p:ℤ) M s)
    (bounds : ∀ side,∀ i<p.n,∀ j<p.n,-(penaltyHeight p:ℤ)≤M side i j ∧ M side i j≤(penaltyHeight p:ℤ))
    (mesh : s.registers 131163=penaltyMesh p)
    (accurate : ∀ side,∀ i j : Fin p.n,|penaltyMesh p*(M side i.val j.val:ℝ)-part side (E i j)|≤penaltyMesh p)
    (raw : ∀ j<p.n,s.memory (s.indices 131166+j)=sig.memory (rawPtr true+j))
    (nom : s.memory (s.indices 131167)=sig.memory (nomPtr true))
    (uword : ∀ j : Fin p.n,s.memory (s.indices 130805+j.val)=sig.memory (nomPtr false+j.val))
    (vword : ∀ j : Fin p.n,s.memory (s.indices 130806+j.val)=sig.memory (nomPtr true+j.val))
    (before : top≤s.indices 131150) (level : s.indices 91010=p.L) (delta : s.registers 90000=p.delta) :
    let B0:=X*(Matrix.diagonal D.eigenvals+coord seed)*W
    ∃ (Ab A w v t u : ℕ) (f : MachineState) (c z : ℂ),
      execute (cachedPhase backend) (w+1+(v+1+(t+1+u))) s=some f ∧ Halted (cachedPhase backend) f ∧
      w≤2*(11*p.n+p.n*(7*fieldBits p+27)+29)+k*(16*p.n+37)+16*p.n+60 ∧
      v≤clock 32 p.n (k+1)+18 ∧ (t:ℝ)≤NLADiscriminantPaddedPrefix.gClock backend p.n+
        NLAFastComputedPhaseRuntime.costBound 7 Ab A (2*p.n+1) (p.n+1) (p.n+1) p.n p.n+10 ∧
      u≤36*p.n+75 ∧ f.indices 130802=k+1 ∧
      PhaseChoice p ⟨D.B,proxyMatrix E base k s.memory⟩ (actualDirection X W s) (nominalDirection p.n s)
        Ab c z ∧
      currentMatrix B0 X W base (k+1) f.memory=D.B+((p.radius:ℂ)*z) • actualDirection X W s ∧
      proxyMatrix E base (k+1) f.memory=proxyMatrix E base k s.memory+((p.radius:ℂ)*z) • nominalDirection p.n s ∧
      frob ((currentMatrix B0 X W base (k+1) f.memory-D.B)-
        (proxyMatrix E base (k+1) f.memory-proxyMatrix E base k s.memory))≤eta p ∧
      (∀ j, ‖D.B.charpoly.eval (D.eigenvals j)‖/(65536*(p.n:ℝ)*(2*(p.n:ℝ)+64*Ab)) ≤
        ‖(currentMatrix B0 X W base (k+1) f.memory).charpoly.eval (D.eigenvals j)‖) ∧
      LogOutside p.n (recordBase p.n base k) top s f ∧
      A≤2*Ab ∧ (Ab:ℝ)≤2*NLADyadicWeightBudget.coordinateBudget c ∧
      potential p ⟨currentMatrix B0 X W base (k+1) f.memory,proxyMatrix E base (k+1) f.memory⟩≥
        potential p ⟨D.B,proxyMatrix E base k s.memory⟩+(m:ℝ)/25 ∧
      (∀ ξ : ℂ,(currentMatrix B0 X W base (k+1) f.memory).charpoly.IsRoot ξ → ∀ j,ξ≠D.eigenvals j) := by
  obtain ⟨Ab,A,w,v,t,u,f,c,z,ex,h,cw,cv,ct,cu,count,phase,actual,nominal,err,nodeBound,patch,ab,wb,disj⟩:=
    cache_with_patch backend p D E seed X W wx s pc ports norm rootWords weightWords rowWords colWords
      xWord yWord dim nodeSaved current rad span past book cnt away lu rv un vn sig rawPtr nomPtr sg.signs
      M cache bounds mesh accurate raw nom uword vword before level delta
  have left : storedOutputDirection p.n sig.memory (nomPtr false)=nominalLeft (inputTerm p.n s):=by
    apply congrArg (WithLp.toLp 2)
    funext j
    exact congrArg (fun q : ℝ=>(q:ℂ)) (uword j).symm
  have right : storedOutputDirection p.n sig.memory (nomPtr true)=nominalRight (inputTerm p.n s):=by
    apply congrArg (WithLp.toLp 2)
    funext j
    exact congrArg (fun q : ℝ=>(q:ℂ)) (vword j).symm
  have gain:=sg.gain
  rw [left,right] at gain
  have value:=gain (termLeft X (inputTerm p.n s)) (termRight W (inputTerm p.n s)) lu rv Ab c z phase
  refine ⟨Ab,A,w,v,t,u,f,c,z,ex,h,cw,cv,ct,cu,count,phase,actual,nominal,err,nodeBound,patch,ab,wb,?_,disj⟩
  rw [actual,nominal]
  exact value

end NLARootBatch.Log
end
