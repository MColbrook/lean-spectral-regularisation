module

public import SpectralRegularisation.Implementation.RootBatchPenaltyPencilFrameWork
public import SpectralRegularisation.Implementation.RootBatchPenaltyCachedEndpointWork
public import SpectralRegularisation.Implementation.RootBatchPencilPhaseUpdateWork

@[expose] public section

/-! A charged batch update from resident signed-coordinate arrays and
the explicit-matrix penalty cache. Both the characteristic pencil and
the penalty coefficient are computed by this program. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace NLARootBatch.Log
open Matrix Polynomial DeterministicSpectralRegularisation NLARootLocalStagePotential NLAResolventTrueVectors
  NLAFFTClientReferenceCauchyPencilCharpolyValues NLAFFTClientReferenceCauchyPencilPairProgram
  NLAExternalUniformMatrixBackend NLABalancedRecoveryStageSequence NLARootBatch.Proxy NLARootBatch.Gather

def cachedPhase (backend : UniformBackend) := sequenceProgram cachedProxy (pencilPhaseUpdate backend)

theorem cached_phase_update {r l k base lambda K L R x y top : ℕ}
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
    (Ds : SourceData p.n 1 1) (ζ : Fin p.n→ℂ) (start sig : MachineState) (ticks : ℕ) (sg : Signed p Ds ζ start sig ticks)
    (M : Bool→ℕ→ℕ→ℤ) (cache : PairCache p.n (fieldBits p) (penaltyHeight p:ℤ) M s)
    (bounds : ∀ side,∀ i<p.n,∀ j<p.n,-(penaltyHeight p:ℤ)≤M side i j ∧ M side i j≤(penaltyHeight p:ℤ))
    (mesh : s.registers 131163=penaltyMesh p)
    (accurate : ∀ side,∀ i j : Fin p.n,|penaltyMesh p*(M side i.val j.val:ℝ)-part side (E i j)|≤penaltyMesh p)
    (raw : ∀ j<p.n,s.memory (s.indices 131166+j)=sig.memory (rawSignBase true p.n start+j))
    (nom : s.memory (s.indices 131167)=sig.memory (nominalSignBase true p.n start))
    (uword : ∀ j : Fin p.n,s.memory (s.indices 130805+j.val)=sig.memory (nominalSignBase false p.n start+j.val))
    (vword : ∀ j : Fin p.n,s.memory (s.indices 130806+j.val)=sig.memory (nominalSignBase true p.n start+j.val))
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
      (∀ j, D.H⁻¹^p.n/(65536*(p.n:ℝ)*(2*(p.n:ℝ)+64*Ab)) ≤
        ‖(currentMatrix B0 X W base (k+1) f.memory).charpoly.eval (D.eigenvals j)‖) ∧
      A≤2*Ab ∧ (Ab:ℝ)≤2*NLADyadicWeightBudget.coordinateBudget c ∧
      (∀ ξ : ℂ,(currentMatrix B0 X W base (k+1) f.memory).charpoly.IsRoot ξ → ∀ j,ξ≠D.eigenvals j) := by
  let B0:=X*(Matrix.diagonal D.eigenvals+coord seed)*W
  obtain ⟨w,g,eg,hg,cg,eps,fr,keep,reg⟩:=cached_proxy_coefficient p Ds ζ start sig ticks sg E s pc M cache bounds mesh
    accurate raw nom uword vword (span.u.trans before) (span.v.trans before) (by rw [book,cnt];exact past.trans before) level delta rad
  let a:={g with pc:=0}
  have ni (i : ℕ) (cl : clean i) (hi : i<131100 ∨ 131119 < i) : a.indices i=s.indices i:=keep i cl hi
  have mem (i : ℕ) (hi : i<top) : a.memory i=s.memory i:=fr i (hi.trans_le before)
  obtain ⟨node,wgt,row,col,xa,ya⟩:=pencil_arrays_frame s a ports mem
  have ps : PencilPorts p.n (k+1) lambda K L R x y top a:=
    ⟨(ni _ (by decide) (by decide)).trans ports.dim,(ni _ (by decide) (by decide)).trans ports.rank,
    (ni _ (by decide) (by decide)).trans ports.node,(ni _ (by decide) (by decide)).trans ports.weight,
    (ni _ (by decide) (by decide)).trans ports.left,(ni _ (by decide) (by decide)).trans ports.right,
    (ni _ (by decide) (by decide)).trans ports.xptr,(ni _ (by decide) (by decide)).trans ports.yptr,
    (ni _ (by decide) (by decide)).trans ports.arena,ports.muLive,ports.weightLive,ports.leftLive,ports.rightLive,ports.xLive,ports.yLive⟩
  have terms:=ledger_frame seed mem past
  obtain ⟨ac,bc,uc,vc⟩:=cached_direction_frame s a span mem ni
  have tl : termLeft X (inputTerm p.n a)=termLeft X (inputTerm p.n s):=by simp only [termLeft,ac]
  have tr : termRight W (inputTerm p.n a)=termRight W (inputTerm p.n s):=by simp only [termRight,bc]
  have nl : nominalLeft (inputTerm p.n a)=nominalLeft (inputTerm p.n s):=by simp only [nominalLeft,uc]
  have nr : nominalRight (inputTerm p.n a)=nominalRight (inputTerm p.n s):=by simp only [nominalRight,vc]
  have sameA : actualDirection X W a=actualDirection X W s:=by simp only [actualDirection,tl,tr]
  have sameN : nominalDirection p.n a=nominalDirection p.n s:=by simp only [nominalDirection,nl,nr]
  obtain ⟨bk,ek⟩:=prior_matrices_frame B0 E X W a.memory s.memory mem past
  have live : InputSpan p.n top a:=⟨by rw [ni 130803 (by decide) (by decide)];exact span.a,
    by rw [ni 130804 (by decide) (by decide)];exact span.b,by rw [ni 130805 (by decide) (by decide)];exact span.u,
    by rw [ni 130806 (by decide) (by decide)];exact span.v⟩
  obtain ⟨la,lb,lc,ld⟩:=away
  have sep : SourcesAway p.n (recordBase p.n base k) a:=⟨by rwa [ni 130803 (by decide) (by decide)],
    by rwa [ni 130804 (by decide) (by decide)],by rwa [ni 130805 (by decide) (by decide)],by rwa [ni 130806 (by decide) (by decide)]⟩
  have close : ‖(⟨a.registers 131140,a.registers 131141⟩:ℂ)-coefficient p (proxyMatrix E base k a.memory) (nominalDirection p.n a)‖≤1/100:=by
    rw [ek,sameN];rw [book,cnt] at eps;exact eps
  obtain ⟨Ab,A,v,t,u,f,z,ex,h,cv,ct,cu,ct',phase,actual,nominal,err,nodeBound,ab,wb,disj⟩:=
    executed_phase_update backend p D E seed X W wx a rfl ps norm (node.trans rootWords)
    (by rw [wgt,terms];exact weightWords) (by rw [row,terms];exact rowWords) (by rw [col,terms];exact colWords)
    (xa.trans (xWord.trans ac.symm)) (ya.trans (yWord.trans bc.symm))
    ((ni _ (by decide) (by decide)).trans dim) ((ni _ (by decide) (by decide)).trans nodeSaved) (bk.trans current)
    ((reg _ (by decide) (by decide)).trans rad) close live past ((ni _ (by decide) (by decide)).trans book)
    ((ni _ (by decide) (by decide)).trans cnt) sep (by rwa [nl,tl]) (by rwa [nr,tr]) (by rwa [tl]) (by rwa [nr])
  rw [ek,sameA,sameN] at phase
  rw [sameA] at actual
  rw [ek,sameN] at nominal
  rw [ek] at err
  rw [cnt] at cg
  have all:=execute_sequence cachedProxy (pencilPhaseUpdate backend) s g f w _ eg hg ex
  exact ⟨Ab,A,w,v,t,u,_,_,z,all,halted_sequence _ _ _ h,cg,cv,ct,cu,ct',phase,actual,nominal,err,nodeBound,ab,wb,disj⟩

end NLARootBatch.Log
end
