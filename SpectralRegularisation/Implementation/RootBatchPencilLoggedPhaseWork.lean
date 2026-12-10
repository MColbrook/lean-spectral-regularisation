module

public import SpectralRegularisation.Implementation.RootBatchPencilLogFramesWork

@[expose] public section

/-! A charged batch phase update starts with the contiguous record log.
Its factor matrices, FFT characteristic pair, approximate proxy coefficient
and padded phase are all computed along the machine execution below. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
namespace NLARootBatch.Log.Pack
open Matrix Polynomial DeterministicSpectralRegularisation NLARootLocalStagePotential NLAResolventTrueVectors
  NLAFFTClientReferenceCauchyPencilCharpolyValues NLAFFTClientReferenceCauchyPencilPairProgram
  NLAExternalUniformMatrixBackend NLABalancedRecoveryStageSequence NLARootBatch.Proxy NLARootBatch.Gather
  NLARootBatch.Packed NLARootBatch.Log

def loggedPhase (backend : UniformBackend) := sequenceProgram readyFactors (cachedPhase backend)

theorem ready_level {s g : MachineState} {t : ℕ} (e : execute readyFactors t s=some g) :
    g.indices 91010=s.indices 91010 :=
  execute_keeps_index readyFactors 91010 t s g (by unfold programKeepsIndex;decide) e

theorem update_from_records {r l k B m : ℕ} (backend : UniformBackend) (p : Parameters)
    (D : SourceData p.n r l) (E X W : CMatrix p.n) (wx : W*X=1) (s : MachineState) (pc : s.pc=0)
    (dim : s.indices 130800=p.n) (cnt : s.indices 130802=k) (bank : s.indices 131202=B)
    (book : s.indices 130801=recordBase p.n B 1) (live : recordBase p.n B (k+1)≤s.indices 31)
    (nodes : s.indices 131141+2*p.n≤s.indices 31)
    (rootWords : lambdaVector p.n (s.indices 131141) s.memory=D.eigenvals) (norm : ∀ i,‖D.eigenvals i‖≤2)
    (current : currentMatrix (X*(Matrix.diagonal D.eigenvals+coord (storedTerm p.n B s.memory))*W) X W
      (recordBase p.n B 1) k s.memory=D.B) (radius : s.registers 106180=p.radius)
    (span : InputSpan p.n (s.indices 31) s) (away : SourcesAway p.n (recordBase p.n (recordBase p.n B 1) k) s)
    (lu : ‖nominalLeft (inputTerm p.n s)-termLeft X (inputTerm p.n s)‖≤signEps p.n p.L)
    (rv : ‖nominalRight (inputTerm p.n s)-termRight W (inputTerm p.n s)‖≤signEps p.n p.L)
    (un : ‖termLeft X (inputTerm p.n s)‖≤1) (vn : ‖nominalRight (inputTerm p.n s)‖≤1/2)
    (sig : MachineState) (rawPtr nomPtr : Bool→ℕ)
    (sg : GainBank p D.B (proxyMatrix E (recordBase p.n B 1) k s.memory) m sig rawPtr nomPtr)
    (M : Bool→ℕ→ℕ→ℤ) (cache : PairCache p.n (fieldBits p) (penaltyHeight p:ℤ) M s)
    (old : s.indices 131150≤s.indices 31)
    (bounds : ∀ side,∀ i<p.n,∀ j<p.n,-(penaltyHeight p:ℤ)≤M side i j ∧ M side i j≤(penaltyHeight p:ℤ))
    (mesh : s.registers 131163=penaltyMesh p)
    (accurate : ∀ side,∀ i j : Fin p.n,|penaltyMesh p*(M side i.val j.val:ℝ)-part side (E i j)|≤penaltyMesh p)
    (raw : ∀ j<p.n,s.memory (s.indices 131166+j)=sig.memory (rawPtr true+j))
    (nom : s.memory (s.indices 131167)=sig.memory (nomPtr true))
    (uword : ∀ j : Fin p.n,s.memory (s.indices 130805+j.val)=sig.memory (nomPtr false+j.val))
    (vword : ∀ j : Fin p.n,s.memory (s.indices 130806+j.val)=sig.memory (nomPtr true+j.val))
    (level : s.indices 91010=p.L) (delta : s.registers 90000=p.delta) :
    let a:=arenaOf _ _ _ _ live
    let B0:=X*(Matrix.diagonal D.eigenvals+coord (storedTerm p.n B s.memory))*W
    let base:=recordBase p.n B 1
    ∃ (Ab A prep w v t u : ℕ) (f : MachineState) (c z : ℂ),
      execute (loggedPhase backend) (prep+1+(w+1+(v+1+(t+1+u)))) s=some f ∧ Halted (loggedPhase backend) f ∧
      prep≤18+1+(factorsClock a+11)+3 ∧
      w≤2*(11*p.n+p.n*(7*fieldBits p+27)+29)+k*(16*p.n+37)+16*p.n+60 ∧
      v≤clock 32 p.n (k+1)+18 ∧ (t:ℝ)≤NLADiscriminantPaddedPrefix.gClock backend p.n+
        NLAFastComputedPhaseRuntime.costBound 7 Ab A (2*p.n+1) (p.n+1) (p.n+1) p.n p.n+10 ∧
      u≤36*p.n+75 ∧ f.indices 130802=k+1 ∧
      PhaseChoice p ⟨D.B,proxyMatrix E base k s.memory⟩ (actualDirection X W s) (nominalDirection p.n s) Ab c z ∧
      currentMatrix B0 X W base (k+1) f.memory=D.B+((p.radius:ℂ)*z) • actualDirection X W s ∧
      proxyMatrix E base (k+1) f.memory=proxyMatrix E base k s.memory+((p.radius:ℂ)*z) • nominalDirection p.n s ∧
      frob ((currentMatrix B0 X W base (k+1) f.memory-D.B)-
        (proxyMatrix E base (k+1) f.memory-proxyMatrix E base k s.memory))≤eta p ∧
      potential p ⟨currentMatrix B0 X W base (k+1) f.memory,proxyMatrix E base (k+1) f.memory⟩≥
        potential p ⟨D.B,proxyMatrix E base k s.memory⟩+(m:ℝ)/25 ∧
      (∀ j, D.H⁻¹^p.n/(65536*(p.n:ℝ)*(2*(p.n:ℝ)+64*Ab)) ≤
        ‖(currentMatrix B0 X W base (k+1) f.memory).charpoly.eval (D.eigenvals j)‖) ∧
      A≤2*Ab ∧ (Ab:ℝ)≤2*NLADyadicWeightBudget.coordinateBudget c := by
  intro a B0 base
  let seed:=storedTerm p.n B s.memory
  let top:=a.R+2*p.n*(k+1)
  have past : recordBase p.n base k≤s.indices 31:=by simpa only [base,record_shift] using live
  obtain ⟨prep,g,pre,hpre,cpre,fg,area,pr,weights,rows,cols⟩:=
    ready_from_log s pc dim cnt bank live nodes span.a span.b
  let d:={g with pc:=0}
  have fr : MemoryFrame s d:=⟨fg.mem,fg.ix,fg.reg,fg.scratch⟩
  have ptr (i : ℕ) (lo : 128000 ≤ i) (hi : i<131200) (ne : i≠131150) :
      d.indices i=s.indices i:=fr.ix i lo hi ne
  have rt : s.indices 31≤top:=fr.scratch.trans_eq area
  have pp : PencilPorts p.n (k+1) (s.indices 131141) a.K a.L a.R (s.indices 130803) (s.indices 130804) top d:=
    ⟨pr.dim,pr.rank,pr.node,pr.weight,pr.left,pr.right,pr.xptr,pr.yptr,pr.arena,pr.muLive,pr.weightLive,
     pr.leftLive,pr.rightLive,pr.xLive,pr.yLive⟩
  have sd : storedTerm p.n B g.memory=seed:=fg.seed live
  rw [sd] at weights rows cols
  obtain ⟨bk,ek⟩:=prior_matrices_frame B0 E X W d.memory s.memory fr.mem past
  obtain ⟨ac,bc,uc,vc⟩:=fr.directions span
  have tl : termLeft X (inputTerm p.n d)=termLeft X (inputTerm p.n s):=by simp only [termLeft,ac]
  have tr : termRight W (inputTerm p.n d)=termRight W (inputTerm p.n s):=by simp only [termRight,bc]
  have nl : nominalLeft (inputTerm p.n d)=nominalLeft (inputTerm p.n s):=by simp only [nominalLeft,uc]
  have nr : nominalRight (inputTerm p.n d)=nominalRight (inputTerm p.n s):=by simp only [nominalRight,vc]
  have aa : actualDirection X W d=actualDirection X W s:=by simp only [actualDirection,tl,tr]
  have nn : nominalDirection p.n d=nominalDirection p.n s:=by simp only [nominalDirection,nl,nr]
  have nodesD : lambdaVector p.n (s.indices 131141) d.memory=D.eigenvals:=
    (funext (read_before _ _ fr.mem nodes)).trans rootWords
  have xa : lambdaVector p.n (s.indices 130803) d.memory=(inputTerm p.n d).a:=by
    simp only [inputTerm,ptr 130803 (by decide) (by decide) (by decide)]
    funext j
    apply Complex.ext <;> rfl
  have ya : lambdaVector p.n (s.indices 130804) d.memory=(inputTerm p.n d).b:=by
    simp only [inputTerm,ptr 130804 (by decide) (by decide) (by decide)]
    funext j
    apply Complex.ext <;> rfl
  have rawD (j : ℕ) (hj : j<p.n) : d.memory (d.indices 131166+j)=sig.memory (rawPtr true+j):=by
    rw [ptr _ (by decide) (by decide) (by decide)];exact (fr.mem _ (by have:=cache.rawLive.trans old;omega)).trans (raw _ hj)
  have nomD : d.memory (d.indices 131167)=sig.memory (nomPtr true):=by
    rw [ptr _ (by decide) (by decide) (by decide)];exact (fr.mem _ (cache.nomLive.trans_le old)).trans nom
  have uD (j : Fin p.n) : d.memory (d.indices 130805+j.val)=sig.memory (nomPtr false+j.val):=
    (congrFun uc j).trans (uword j)
  have vD (j : Fin p.n) : d.memory (d.indices 130806+j.val)=sig.memory (nomPtr true+j.val):=
    (congrFun vc j).trans (vword j)
  have sgD : GainBank p D.B (proxyMatrix E base k d.memory) m sig rawPtr nomPtr:=by rw [ek];exact sg
  obtain ⟨Ab,A,w,v,t,u,f,c,z,run,h,cw,cv,ct,cu,count,phase,actual,nominal,err,nodeBound,ab,wb,gain,disj⟩:=
    recorded_gain backend p D E seed X W wx d rfl pp norm nodesD weights rows cols xa ya
      ((ptr _ (by decide) (by decide) (by decide)).trans dim) (ptr _ (by decide) (by decide) (by decide))
      (bk.trans current) ((fr.reg _ (by decide)).trans radius) (fr.preserved_inputs span rt) (past.trans rt)
      ((ptr _ (by decide) (by decide) (by decide)).trans book) ((ptr _ (by decide) (by decide) (by decide)).trans cnt)
      (fr.preserved_apart away) (by rwa [nl,tl]) (by rwa [nr,tr]) (by rwa [tl]) (by rwa [nr])
      sig rawPtr nomPtr sgD M (fr.cache cache old) bounds ((fr.reg _ (by decide)).trans mesh) accurate rawD nomD uD vD
      area.ge ((ready_level pre).trans level) ((fr.reg _ (by decide)).trans delta)
  rw [aa,nn,ek] at phase
  rw [aa] at actual
  rw [nn,ek] at nominal
  rw [ek] at err gain
  have all:=execute_sequence _ _ s g f prep _ pre hpre run
  exact ⟨Ab,A,prep,w,v,t,u,_,c,z,all,halted_sequence _ _ _ h,cpre,cw,cv,ct,cu,count,phase,actual,nominal,err,gain,nodeBound,ab,wb⟩

end NLARootBatch.Log.Pack
end
