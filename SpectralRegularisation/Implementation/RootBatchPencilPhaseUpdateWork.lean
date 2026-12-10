module

public import SpectralRegularisation.Implementation.RootBatchExecutedHistoryPencilWork
public import SpectralRegularisation.Implementation.RootBatchPencilVectorFrameWork
public import SpectralRegularisation.Implementation.RootBatchPhysicalPhaseAppendWork

@[expose] public section

/-! The FFT pair producer, phase-input setup, padded phase search and
physical pending-record append form one executable update. The coefficient
and the stored rank arrays are its inputs. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace NLARootBatch.Log
open Matrix Polynomial DeterministicSpectralRegularisation NLARootLocalStagePotential NLAResolventTrueVectors
  NLAFFTClientReferenceCauchyPencilCharpolyValues NLAFFTClientReferenceCauchyPencilPairProgram
  NLAExternalUniformMatrixBackend NLABalancedRecoveryStageSequence NLAExponentialWeightCoefficientProgram

def pencilPhaseUpdate (backend : UniformBackend) := sequenceProgram pencilAndPorts (phaseAppend backend)

theorem executed_phase_update {r l k base lambda K L R x y top : ℕ}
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
    (close : ‖(⟨s.registers 131140,s.registers 131141⟩:ℂ)-coefficient p (proxyMatrix E base k s.memory) (nominalDirection p.n s)‖≤1/100)
    (span : InputSpan p.n top s) (past : recordBase p.n base k≤top) (book : s.indices 130801=base)
    (cnt : s.indices 130802=k) (away : SourcesAway p.n (recordBase p.n base k) s)
    (lu : ‖nominalLeft (inputTerm p.n s)-termLeft X (inputTerm p.n s)‖≤Gather.signEps p.n p.L)
    (rv : ‖nominalRight (inputTerm p.n s)-termRight W (inputTerm p.n s)‖≤Gather.signEps p.n p.L)
    (un : ‖termLeft X (inputTerm p.n s)‖≤1) (vn : ‖nominalRight (inputTerm p.n s)‖≤1/2) :
    let B0:=X*(Matrix.diagonal D.eigenvals+coord seed)*W
    ∃ (Ab A v t u : ℕ) (f : MachineState) (z : ℂ),
      execute (pencilPhaseUpdate backend) (v+1+(t+1+u)) s=some f ∧ Halted (pencilPhaseUpdate backend) f ∧
      v≤clock 32 p.n (k+1)+18 ∧ (t:ℝ)≤NLADiscriminantPaddedPrefix.gClock backend p.n+
        NLAFastComputedPhaseRuntime.costBound 7 Ab A (2*p.n+1) (p.n+1) (p.n+1) p.n p.n+10 ∧
      u≤36*p.n+75 ∧ f.indices 130802=k+1 ∧
      PhaseChoice p ⟨D.B,proxyMatrix E base k s.memory⟩ (actualDirection X W s) (nominalDirection p.n s)
        Ab (⟨s.registers 131140,s.registers 131141⟩:ℂ) z ∧
      currentMatrix B0 X W base (k+1) f.memory=D.B+((p.radius:ℂ)*z) • actualDirection X W s ∧
      proxyMatrix E base (k+1) f.memory=proxyMatrix E base k s.memory+((p.radius:ℂ)*z) • nominalDirection p.n s ∧
      frob ((currentMatrix B0 X W base (k+1) f.memory-D.B)-
        (proxyMatrix E base (k+1) f.memory-proxyMatrix E base k s.memory))≤eta p ∧
      (∀ j, D.H⁻¹^p.n/(65536*(p.n:ℝ)*(2*(p.n:ℝ)+64*Ab)) ≤
        ‖(currentMatrix B0 X W base (k+1) f.memory).charpoly.eval (D.eigenvals j)‖) ∧
      A≤2*Ab ∧ (Ab:ℝ)≤2*NLADyadicWeightBudget.coordinateBudget (⟨s.registers 131140,s.registers 131141⟩:ℂ) ∧
      (∀ ξ : ℂ,(currentMatrix B0 X W base (k+1) f.memory).charpoly.IsRoot ξ → ∀ j,ξ≠D.eigenvals j) := by
  let B0:=X*(Matrix.diagonal D.eigenvals+coord seed)*W
  obtain ⟨v,P,Q,bound,g,q,ee,he,c,abi,topBound,deg,pencil,pw,qw,nw,coef,radius,frame,ix⟩:=
    ready_history_pencil (by have:=p.order;omega) D.eigenvals seed X W wx s pc ports norm
      rootWords weightWords rowWords colWords xWord yWord dim nodeSaved
  let a:={g with pc:=0}
  have ni (i : ℕ) (hi : 50300 ≤ i) : a.indices i=s.indices i:=ix i hi
  have ab : PhaseInputs p.n P Q lambda bound a:=⟨⟨abi.g.degreeValue,abi.g.pSource,abi.g.qSource,abi.g.arena⟩,
    abi.pLength,abi.qLength,abi.count,abi.pPtr,abi.qPtr,abi.nodePtr,abi.dim,abi.pLive,abi.qLive,abi.nodesLive⟩
  have fr (x : ℕ) (h : x<top) : a.memory x=s.memory x:=frame x h
  obtain ⟨ca,cb,cu,cv⟩:=fft_input_vectors_frame (f:=a) span fr ni
  have vl : termLeft X (inputTerm p.n a)=termLeft X (inputTerm p.n s):=by simp only [termLeft,ca]
  have vr : termRight W (inputTerm p.n a)=termRight W (inputTerm p.n s):=by simp only [termRight,cb]
  have nl : nominalLeft (inputTerm p.n a)=nominalLeft (inputTerm p.n s):=by simp only [nominalLeft,cu]
  have nr : nominalRight (inputTerm p.n a)=nominalRight (inputTerm p.n s):=by simp only [nominalRight,cv]
  have act : actualDirection X W a=actualDirection X W s:=by simp only [actualDirection,vl,vr]
  have nom : nominalDirection p.n a=nominalDirection p.n s:=by simp only [nominalDirection,nl,nr]
  obtain ⟨bk,ek⟩:=prior_matrices_frame B0 E X W a.memory s.memory fr past
  have cur : currentMatrix B0 X W base k a.memory=D.B:=bk.trans current
  have low : InputSpan p.n bound a:=⟨by rw [ni 130803 (by decide)];exact span.a.trans topBound,
    by rw [ni 130804 (by decide)];exact span.b.trans topBound,by rw [ni 130805 (by decide)];exact span.u.trans topBound,
    by rw [ni 130806 (by decide)];exact span.v.trans topBound⟩
  obtain ⟨ha,hb,hu,hv⟩:=away
  have safe : SourcesAway p.n (recordBase p.n base k) a:=
    ⟨by simpa only [ni 130803 (by decide)] using ha,by simpa only [ni 130804 (by decide)] using hb,
    by simpa only [ni 130805 (by decide)] using hu,by simpa only [ni 130806 (by decide)] using hv⟩
  have cw : coefficientInput a=(⟨s.registers 131140,s.registers 131141⟩:ℂ):=coef
  obtain ⟨Ab,A,t,u,mid,last,z,ex,h,ct,cu',count,_,phase,newB,newE,err,node,abound,bb,disj⟩:=
    physical_phase_append backend p D B0 E X W q a rfl ab (radius.trans rad) cur
      (by rw [cw,nom,ek];exact close) deg (by simpa only [act,current] using pencil)
      (by simpa only [current] using pw) qw nw low (past.trans topBound) ((ni _ (by decide)).trans dim)
      ((ni _ (by decide)).trans book) ((ni _ (by decide)).trans cnt) safe (by rwa [vl,nl])
      (by rwa [vr,nr]) (by rwa [vl]) (by rwa [nr])
  rw [cw,nom,act,ek] at phase
  rw [act] at newB
  rw [nom,ek] at newE
  rw [ek] at err
  rw [cw] at bb
  have all:=execute_sequence pencilAndPorts (phaseAppend backend) s g last v _ ee he ex
  exact ⟨Ab,A,v,t,u,_,z,all,halted_sequence _ _ _ h,c,ct,cu',count,phase,newB,newE,err,node,abound,bb,disj⟩

end NLARootBatch.Log
end
