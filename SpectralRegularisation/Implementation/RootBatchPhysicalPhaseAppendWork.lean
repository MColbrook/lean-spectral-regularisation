module

public import SpectralRegularisation.Implementation.RootBatchPhaseInputMemoryWork

@[expose] public section

/-! Composition of the physical padded phase search and the charged
record appender. Previously stored history and direction factors are
recovered from the low memory frame of the discriminant caller. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.Log
open Matrix Polynomial DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootLocalStagePotential
  NLAExternalUniformMatrixBackend NLAExponentialWeightCoefficientProgram NLABalancedRecoveryStageSequence NLARootBatch.Gather
open scoped Matrix.Norms.L2Operator

def actualDirection {n : ℕ} (X W : CMatrix n) (s : MachineState) :=
  rankDirection (termLeft X (inputTerm n s)) (termRight W (inputTerm n s))
def nominalDirection (n : ℕ) (s : MachineState) :=
  rankDirection (nominalLeft (inputTerm n s)) (nominalRight (inputTerm n s))
def phaseAppend (backend : UniformBackend) :=
  sequenceProgram (NLADiscriminantPaddedPrefix.paddedPhaseProgram backend 128) appendCode

theorem physical_phase_append {r s P Q nodes top base k : ℕ} (backend : UniformBackend)
    (p : Parameters) (D : SourceData p.n r s) (B0 E0 X W : CMatrix p.n) (q : Polynomial ℂ)
    (a : MachineState) (pc : a.pc=0) (abi : PhaseInputs p.n P Q nodes top a)
    (radius : a.registers 43=p.radius)
    (current : currentMatrix B0 X W base k a.memory=D.B)
    (close : ‖coefficientInput a-coefficient p (proxyMatrix E0 base k a.memory) (nominalDirection p.n a)‖≤1/100)
    (degree : q.natDegree<p.n)
    (pencil : ∀ t : ℂ,(D.B+t • actualDirection X W a).charpoly=D.B.charpoly-C t*q)
    (pw : ∀ i<p.n+1,NLAPolynomialDegree.readComplex a.memory P i=D.B.charpoly.coeff i)
    (qw : ∀ i<p.n+1,NLAPolynomialDegree.readComplex a.memory Q i=q.coeff i)
    (nw : ∀ j : Fin p.n,NLAPolynomialDegree.readComplex a.memory nodes j.val=D.eigenvals j)
    (span : InputSpan p.n top a) (past : recordBase p.n base k≤top) (dim : a.indices 130800=p.n)
    (book : a.indices 130801=base) (count : a.indices 130802=k) (away : SourcesAway p.n (recordBase p.n base k) a)
    (lu : ‖nominalLeft (inputTerm p.n a)-termLeft X (inputTerm p.n a)‖≤signEps p.n p.L)
    (rv : ‖nominalRight (inputTerm p.n a)-termRight W (inputTerm p.n a)‖≤signEps p.n p.L)
    (un : ‖termLeft X (inputTerm p.n a)‖≤1) (vn : ‖nominalRight (inputTerm p.n a)‖≤1/2) :
    ∃ (Ab A t u : ℕ) (mid f : MachineState) (z : ℂ),
      execute (phaseAppend backend) (t+1+u) a=some f ∧ Halted (phaseAppend backend) f ∧
      (t:ℝ)≤NLADiscriminantPaddedPrefix.gClock backend p.n+
        NLAFastComputedPhaseRuntime.costBound 7 Ab A (2*p.n+1) (p.n+1) (p.n+1) p.n p.n+10 ∧
      u≤36*p.n+75 ∧ f.indices 130802=k+1 ∧
      (⟨mid.registers 4,mid.registers 5⟩:ℂ)=(p.radius:ℂ)*z ∧
      PhaseChoice p ⟨D.B,proxyMatrix E0 base k a.memory⟩ (actualDirection X W a) (nominalDirection p.n a) Ab (coefficientInput a) z ∧
      currentMatrix B0 X W base (k+1) f.memory=D.B+((p.radius:ℂ)*z) • actualDirection X W a ∧
      proxyMatrix E0 base (k+1) f.memory=proxyMatrix E0 base k a.memory+((p.radius:ℂ)*z) • nominalDirection p.n a ∧
      frob ((currentMatrix B0 X W base (k+1) f.memory-D.B)-
        (proxyMatrix E0 base (k+1) f.memory-proxyMatrix E0 base k a.memory))≤eta p ∧
      (∀ j, D.H⁻¹^p.n/(65536*(p.n:ℝ)*(2*(p.n:ℝ)+64*Ab)) ≤
        ‖(currentMatrix B0 X W base (k+1) f.memory).charpoly.eval (D.eigenvals j)‖) ∧
      A≤2*Ab ∧ (Ab:ℝ)≤2*NLADyadicWeightBudget.coordinateBudget (coefficientInput a) ∧
      (∀ ξ : ℂ,(currentMatrix B0 X W base (k+1) f.memory).charpoly.IsRoot ξ → ∀ j,ξ≠D.eigenvals j) := by
  obtain ⟨_,Ab,A,t,mid,z,ex,halt,c,scalar,phase,nodesBound,disjoint,roundBound,weightBound,_,frame,ix,_⟩:=
    phase_at_old_nodes backend p D (actualDirection X W a) (nominalDirection p.n a) (proxyMatrix E0 base k a.memory) q
      a pc abi radius close degree pencil pw qw nw
  let v:={mid with pc:=0}
  have ni (i : ℕ) (h : 40520 ≤ i) : v.indices i=a.indices i:=ix i h
  obtain ⟨av,bv,uu,vv⟩:=input_vectors_frame (f:=v) span frame ni
  have act : actualDirection X W v=actualDirection X W a:=by simp only [actualDirection,termLeft,termRight,av,bv]
  have nom : nominalDirection p.n v=nominalDirection p.n a:=by simp only [nominalDirection,nominalLeft,nominalRight,uu,vv]
  obtain ⟨oldB,oldE⟩:=prior_matrices_frame B0 E0 X W v.memory a.memory frame past
  have far : SourcesAway p.n (recordBase p.n base k) v:=by
    obtain ⟨ha,hb,hu,hv⟩:=away
    exact ⟨by simpa only [ni 130803 (by decide)] using ha,by simpa only [ni 130804 (by decide)] using hb,
      by simpa only [ni 130805 (by decide)] using hu,by simpa only [ni 130806 (by decide)] using hv⟩
  obtain ⟨u,last,ea,ha,clk,next,actualUpdate,nominalUpdate,_,_⟩:=physical_update B0 E0 X W v rfl
    ((ni _ (by decide)).trans dim) ((ni _ (by decide)).trans book) ((ni _ (by decide)).trans count) far
  obtain ⟨ta,tn⟩:=factors_decode X W (inputTerm p.n v)
  have scalar' : (inputTerm p.n v).t=(p.radius:ℂ)*z:=scalar
  change actual X W (inputTerm p.n v)=(inputTerm p.n v).t • actualDirection X W v at ta
  change nominal (inputTerm p.n v)=(inputTerm p.n v).t • nominalDirection p.n v at tn
  rw [scalar',act] at ta
  rw [scalar',nom] at tn
  rw [ta,oldB,current] at actualUpdate
  rw [tn,oldE] at nominalUpdate
  have all:=execute_sequence (NLADiscriminantPaddedPrefix.paddedPhaseProgram backend 128) appendCode a mid last t u ex halt ea
  have done:=halted_sequence (NLADiscriminantPaddedPrefix.paddedPhaseProgram backend 128) appendCode last ha
  refine ⟨Ab,A,t,u,mid,_,z,all,done,c,clk,next,scalar,phase,actualUpdate,nominalUpdate,?_,?_,roundBound,weightBound,?_⟩
  · change frob ((currentMatrix B0 X W base (k+1) last.memory-D.B)-
      (proxyMatrix E0 base (k+1) last.memory-proxyMatrix E0 base k a.memory))≤eta p
    rw [actualUpdate,nominalUpdate,add_sub_cancel_left,add_sub_cancel_left]
    exact phase_mismatch p _ _ _ _ _ Ab _ z phase lu rv un vn
  · change ∀ j, _≤‖(currentMatrix B0 X W base (k+1) last.memory).charpoly.eval (D.eigenvals j)‖
    rw [actualUpdate];exact nodesBound
  · change ∀ ξ : ℂ,(currentMatrix B0 X W base (k+1) last.memory).charpoly.IsRoot ξ → _
    rw [actualUpdate];exact disjoint

end NLARootBatch.Log
end
