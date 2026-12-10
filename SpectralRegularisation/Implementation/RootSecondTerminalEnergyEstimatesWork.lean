module

public import SpectralRegularisation.Implementation.RootTerminalRescanWindowWork
public import SpectralRegularisation.Implementation.RootTerminalNormSourceWork
public import SpectralRegularisation.Implementation.RootTerminalEstimatesWork

@[expose] public section

/-! The second terminal pass takes its weights from the newly installed
basis. The three argument writes connect the new squared-energy arrays to
the pre-existing dyadic square-root program. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLARootTerminalDirection NLARootTerminalNorm NLARootIndividualReference NLAIndividualCoordinateAdjustment
  NLANaturalIndexCode NLABalancedRecoveryStageSequence
open scoped Matrix.Norms.L2Operator

def energyPorts : List Assignment := [.literal 6 0,.add 120010 114002 6,.add 120011 114003 6]
def binding (s : MachineState) := run energyPorts {s with pc:=0}
def measureProgram := sequenceProgram scanProgram
  (sequenceProgram (program energyPorts) (sequenceProgram (oneProgram true) (oneProgram false)))

theorem recurrent_estimates {p : Parameters} {A B E : CMatrix p.n} {b r s : MachineState}
    (h : TerminalRescan p A B E b r s) (small : p.n<1048576) (bad : s.indices 114013≠0)
    (words : ∀ i : Fin p.n,
      NLAPolynomialDegree.readComplex s.memory (s.indices 114002) i.val=(columnNormSq p.n b i:ℂ) ∧
      NLAPolynomialDegree.readComplex s.memory (s.indices 114003) i.val=(rowNormSq p.n b i:ℂ)) :
    ∃ (ticks : ℕ) (f : MachineState) (i : Fin p.n) (bits : ℕ),
      execute measureProgram ticks {s with pc:=0}=some f ∧ Halted measureProgram f ∧
      ticks≤12*p.n+16*bits+76 ∧ f.memory=s.memory ∧ f.indices 4=i.val ∧ f.indices 0=p.n ∧
      (∀ k,7≤k → k≠129010 → k≠120010 → k≠120011 → f.indices k=s.indices k) ∧
      (∀ k,8≤k → k≠129031 → k≠129032 → f.registers k=s.registers k) ∧
      Qterm p<‖basisProjector (physicalX p.n b) (physicalW p.n b) i‖ /
        NLASpectralBounds.nearestGap (physicalValues p.n b) i ∧
      length ((physicalW p.n b) i)≤f.registers 129031 ∧
      f.registers 129031≤(101/100)*length ((physicalW p.n b) i) ∧
      length (fun j=>physicalX p.n b j i)≤f.registers 129032 ∧
      f.registers 129032≤(101/100)*length (fun j=>physicalX p.n b j i) := by
  obtain ⟨t,q,i,es,hs,tc,qi,qn,qm,qk,qr,_,_,violate⟩:=terminal_rescan_argmax h small bad
  let a:=binding q
  have setup:=program_correct energyPorts {q with pc:=0} rfl
  have exs : execute (program energyPorts) 3 {q with pc:=0}=some a:=setup.1
  have hhs : Halted (program energyPorts) a:=setup.2.1
  have am : a.memory=q.memory:=run_memory _ _
  have ar : a.registers=q.registers:=run_reals _ _
  have ab (j : ℕ) (h6 : j≠6) (h10 : j≠120010) (h11 : j≠120011) : a.indices j=q.indices j:=by
    simp [a,binding,energyPorts,run,applyAssignment,destination,value,Function.update_apply,h6,h10,h11]
  have xptr : a.indices 120010=q.indices 114002:=by
    simp [a,binding,energyPorts,run,applyAssignment,destination,value,Function.update_apply]
  have yptr : a.indices 120011=q.indices 114003:=by
    simp [a,binding,energyPorts,run,applyAssignment,destination,value,Function.update_apply]
  let u:={a with pc:=0}
  have uq : energy true u=rowNormSq p.n b i:=by
    change a.memory (a.indices 120011+2*a.indices 4)=_
    rw [am,qm,yptr,qk _ (by decide),ab _ (by decide) (by decide) (by decide),qi]
    exact congrArg Complex.re (words i).2
  have ux : energy false u=columnNormSq p.n b i:=by
    change a.memory (a.indices 120010+2*a.indices 4)=_
    rw [am,qm,xptr,qk _ (by decide),ab _ (by decide) (by decide) (by decide),qi]
    exact congrArg Complex.re (words i).1
  obtain ⟨bits,wp,wh,wl,xp,xh,xl⟩:=recurrent_energy_window b h.installed.materialized.left_inverse i
  obtain ⟨t1,mid,e1,h1,c1,rl,ru,rm,rk,rg⟩:=one_correct true bits u rfl (uq ▸ wp) (uq ▸ wh) (uq ▸ wl)
  let v:={mid with pc:=0}
  have vx : energy false v=columnNormSq p.n b i:=by
    change mid.memory (mid.indices 120010+2*mid.indices 4)=_
    rw [rm,rk _ (by decide),rk _ (by decide)];exact ux
  obtain ⟨t2,z,e2,h2,c2,zl,zu,zm,zk,zg⟩:=one_correct false bits v rfl (vx ▸ xp) (vx ▸ xh) (vx ▸ xl)
  have both:=execute_sequence _ _ _ _ _ _ _ e1 h1 e2
  have bothH:=halted_sequence (oneProgram true) (oneProgram false) _ h2
  have after:=execute_sequence _ _ _ _ _ _ _ exs hhs both
  have afterH:=halted_sequence (program energyPorts) _ _ bothH
  have keep : z.registers 129031=mid.registers 129031:=zg _ (by decide) (by decide)
  refine ⟨t+1+(3+1+(t1+1+t2)),_,i,bits,execute_sequence _ _ _ _ _ _ _ es hs after,halted_sequence _ _ _ afterH,
    by omega,zm.trans (rm.trans (am.trans qm)),
    (zk _ (by decide)).trans ((rk _ (by decide)).trans ((ab _ (by decide) (by decide) (by decide)).trans qi)),
    (zk _ (by decide)).trans ((rk _ (by decide)).trans ((ab _ (by decide) (by decide) (by decide)).trans qn)),?_,?_,violate,?_,?_,?_,?_⟩
  · intro j lo hi h10 h11
    exact (zk j hi).trans ((rk j hi).trans ((ab j (by omega) h10 h11).trans (qk j lo)))
  · intro j lo rw rx
    exact (zg j lo rx).trans ((rg j lo rw).trans ((congrFun ar j).trans (qr j (by omega))))
  · change _≤z.registers 129031
    rw [keep];rwa [uq] at rl
  · change z.registers 129031≤_
    rw [keep];rwa [uq] at ru
  · change _≤z.registers 129032
    rwa [vx] at zl
  · change z.registers 129032≤_
    rwa [vx] at zu
end NLARootTerminalContinuation
end
