module

public import SpectralRegularisation.Implementation.RootBatchPhysicalPhaseWork

@[expose] public section

/-! Reuses the physical program and proof of RootBatchPhysicalPhaseWork while retaining the old characteristic-polynomial value at each reference pole. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch
open Matrix Polynomial DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootLocalStagePotential
  NLAExternalUniformMatrixBackend NLAExponentialWeightCoefficientProgram

theorem phase_at_old_nodes_relative {r s P Q nodes B : ℕ} (backend : UniformBackend)
    (p : Parameters) (D : SourceData p.n r s) (F F0 E : CMatrix p.n) (q : Polynomial ℂ)
    (a : MachineState) (pc : a.pc=0) (abi : PhaseInputs p.n P Q nodes B a)
    (radius : a.registers 43=p.radius) (close : ‖coefficientInput a-coefficient p E F0‖≤1/100)
    (degree : q.natDegree<p.n)
    (pencil : ∀ t : ℂ,(D.B+t • F).charpoly=D.B.charpoly-C t*q)
    (pw : ∀ i<p.n+1,NLAPolynomialDegree.readComplex a.memory P i=D.B.charpoly.coeff i)
    (qw : ∀ i<p.n+1,NLAPolynomialDegree.readComplex a.memory Q i=q.coeff i)
    (nw : ∀ j : Fin p.n,NLAPolynomialDegree.readComplex a.memory nodes j.val=D.eigenvals j) :
    ∃ (Fend Ab A ticks : ℕ) (f : MachineState) (z : ℂ),
      execute (NLADiscriminantPaddedPrefix.paddedPhaseProgram backend 128) ticks a=some f ∧
      Halted (NLADiscriminantPaddedPrefix.paddedPhaseProgram backend 128) f ∧
      (ticks:ℝ)≤NLADiscriminantPaddedPrefix.gClock backend p.n+
        NLAFastComputedPhaseRuntime.costBound 7 Ab A (2*p.n+1) (p.n+1) (p.n+1) p.n p.n+10 ∧
      (⟨f.registers 4,f.registers 5⟩:ℂ)=(p.radius:ℂ)*z ∧ PhaseChoice p ⟨D.B,E⟩ F F0 Ab (coefficientInput a) z ∧
      (∀ j, ‖D.B.charpoly.eval (D.eigenvals j)‖/(65536*(p.n:ℝ)*(2*(p.n:ℝ)+64*Ab)) ≤
        ‖(D.B+((p.radius:ℂ)*z) • F).charpoly.eval (D.eigenvals j)‖) ∧
      (∀ ξ : ℂ,(D.B+((p.radius:ℂ)*z) • F).charpoly.IsRoot ξ→∀ j,ξ≠D.eigenvals j) ∧
      A≤2*Ab ∧ (Ab:ℝ)≤2*NLADyadicWeightBudget.coordinateBudget (coefficientInput a) ∧
      B≤Fend ∧ (∀ x,x<B→ f.memory x=a.memory x) ∧ (∀ i,40520 ≤ i→f.indices i=a.indices i) ∧
      (∀ i,73 ≤ i→f.registers i=a.registers i) := by
  let c:=coefficient p E F0
  obtain ⟨Fend,Ab,_,A,_,ticks,f,_,z,_,_,grow,_,_,ex,hh,clk,_,_,_,apos,low,up,ab,scalar,rad,weighted,avoid,mem,ind,rea⟩:=
    NLADiscriminantPaddedRuntime.paddedPhaseProgram_with_rate backend 7 p.n p.n P Q nodes B
      (by decide) p.order le_rfl D.B.charpoly q D.B.charpoly_monic D.simple (by simp) degree p.radius c a pc
      abi.g abi.pLength abi.qLength abi.count abi.pPtr abi.qPtr abi.nodePtr abi.dim radius close
      abi.pLive abi.qLive abi.nodesLive pw qw
  have phase : PhaseChoice p ⟨D.B,E⟩ F F0 Ab (coefficientInput a) z:=by
    refine ⟨close,low,?_,?_⟩
    · simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using rad
    · intro w hw
      have hw0:=weighted w hw
      rw [scalar,←pencil ((p.radius:ℂ)*z),←pencil ((p.radius:ℂ)*w)] at hw0
      exact hw0
  have pn : 0<(p.n:ℝ):=by exact_mod_cast (by have:=p.order;omega : 0<p.n)
  have den : 0<65536*(p.n:ℝ)*(2*(p.n:ℝ)+64*Ab):=by positivity
  have keep:=trial_keeps_old_nodes D q _ ((p.radius:ℂ)*z) _ den (pencil _) (by
    intro j
    have w:=avoid j.val j.isLt
    rw [nw j,scalar] at w
    exact w)
  have relative (j:Fin p.n):‖D.B.charpoly.eval (D.eigenvals j)‖/(65536*(p.n:ℝ)*(2*(p.n:ℝ)+64*Ab))≤‖(D.B+((p.radius:ℂ)*z) • F).charpoly.eval (D.eigenvals j)‖:=by
    have w:=avoid j.val j.isLt
    rw [nw j,scalar] at w
    rw [pencil _,eval_sub,eval_mul,eval_C]
    exact w
  exact ⟨Fend,Ab,A,ticks,f,z,ex,hh,clk,scalar,phase,relative,keep.2,ab,up,grow,fun x hx=>mem x (Or.inl hx),ind,rea⟩

end NLARootBatch
end
