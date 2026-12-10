module

public import SpectralRegularisation.Implementation.RootTerminalNormSourceWork

@[expose] public section

/-! A single program takes a terminal first-dispatch state, selects a
violating label, and computes both positive upper norm estimates. -/
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalNorm
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLABalancedRecoveryStageSequence
  NLARootTerminalDirection NLARootLiteralFirstSelection NLARootLocalStagePotential NLARootFirstIndividualUpdate
open scoped Matrix.Norms.L2Operator

def sourceProgram : Program := sequenceProgram scanProgram (sequenceProgram (oneProgram true) (oneProgram false))

theorem source_estimates {n : ℕ} {A : CMatrix n} {δ : ℝ} {seed : Program}
    {p : Parameters} {s : MachineState} (h : Result n A δ seed p s) (flag : s.indices 120190=3) :
    ∃ (ticks : ℕ) (f : MachineState) (i : Fin n), execute sourceProgram ticks {s with pc:=0}=some f ∧
      Halted sourceProgram f ∧ ticks≤12*n+16*basisExponent n p.L+72 ∧ f.memory=s.memory ∧
      f.indices 4=i.val ∧ f.indices 0=n ∧
      (∀ k,7≤k → k≠129010 → f.indices k=s.indices k) ∧
      (∀ k,8≤k → k≠129031 → k≠129032 → f.registers k=s.registers k) ∧
      Qterm p<‖basisProjector (matrix n s 120002) (matrix n s 120003) i‖ /
        NLASpectralBounds.nearestGap (nodes n s) i ∧
      length ((matrix n s 120003) i)≤f.registers 129031 ∧
      f.registers 129031≤(101/100)*length ((matrix n s 120003) i) ∧
      length (fun j=>matrix n s 120002 j i)≤f.registers 129032 ∧
      f.registers 129032≤(101/100)*length (fun j=>matrix n s 120002 j i) := by
  obtain ⟨t,q,i,scan,hs,tc,qi,qn,qm,qk,qr,_,_,violation⟩:=scan_chosen h flag
  let b:=basisExponent n p.L
  let u:={q with pc:=0}
  have uq : energy true u=rowSquare n s i := by
    change q.memory (q.indices 120011+2*q.indices 4)=_
    rw [qm,qk _ (by decide),qi]
    exact congrArg Complex.re (h.statistics_words i).2.1
  have ux : energy false u=columnSquare n s i := by
    change q.memory (q.indices 120010+2*q.indices 4)=_
    rw [qm,qk _ (by decide),qi]
    exact congrArg Complex.re (h.statistics_words i).1
  have bounds:=energy_window h i
  obtain ⟨t1,r,rr,hr,rc,rl,ru,rm,rk,rg⟩:=one_correct true b u rfl
    (uq ▸ bounds.1) (uq ▸ bounds.2.1) (uq ▸ bounds.2.2.1)
  let v:={r with pc:=0}
  have vx : energy false v=columnSquare n s i := by
    change r.memory (r.indices 120010+2*r.indices 4)=_
    rw [rm,rk _ (by decide),rk _ (by decide)]
    exact ux
  obtain ⟨t2,z,rz,hz,zc,zl,zu,zm,zk,zg⟩:=one_correct false b v rfl
    (vx ▸ bounds.2.2.2.1) (vx ▸ bounds.2.2.2.2.1) (vx ▸ bounds.2.2.2.2.2)
  have inner:=execute_sequence _ _ _ _ _ _ _ rr hr rz
  have hh:=halted_sequence (oneProgram true) (oneProgram false) _ hz
  have keep : z.registers 129031=r.registers 129031 :=zg _ (by decide) (by decide)
  refine ⟨t+1+(t1+1+t2),_,i,execute_sequence _ _ _ _ _ _ _ scan hs inner,
    halted_sequence _ _ _ hh,by dsimp only [b] at rc zc;omega,zm.trans (rm.trans qm),
    (zk _ (by decide)).trans ((rk _ (by decide)).trans qi),
    (zk _ (by decide)).trans ((rk _ (by decide)).trans qn),?_,?_,violation,?_,?_,?_,?_⟩
  · intro k hk avoid
    exact (zk k avoid).trans ((rk k avoid).trans (qk k hk))
  · intro k hk rw rx
    exact (zg k hk rx).trans ((rg k hk rw).trans (qr k (by omega)))
  · change _≤z.registers 129031
    rw [keep];rwa [uq] at rl
  · change z.registers 129031≤_
    rw [keep];rwa [uq] at ru
  · change _≤z.registers 129032
    rwa [vx] at zl
  · change z.registers 129032≤_
    rwa [vx] at zu
end NLARootTerminalNorm
end
