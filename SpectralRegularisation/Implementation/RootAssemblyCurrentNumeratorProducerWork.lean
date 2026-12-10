module

public import SpectralRegularisation.Implementation.RootAssemblyActualCurrentSourceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace NLARootBatch.ReferenceStarter
open DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootOldPoleInitialRuntime NLARootOldPoleOneColumn NLAIndividualMatrixVector NLAMatrixMemoryRefinement
  NLAResolventTrueVectors NLARootOldPoleFrobenius NLARootBatch.ReferenceTransport
  NLANaturalIndexCode NLABalancedRecoveryStageSequence

def currentNumerators {q R:ℕ} (sch:NLAFixedRankMatrix.Scheme q R):Program:=
  sequenceProgram (startAtReference sch) (program saveStarterNumerators)

/-- The original matching rank-one Q and S are created and published by
one fixed execution at any genuinely reached flag-two reference. -/
theorem execute_current_numerators {q R:ℕ} (sch:NLAFixedRankMatrix.Scheme q R) (hq:2≤q)
    {p:Parameters} {A base:CMatrix p.n} {j:ℕ} {s ready sel:MachineState}
    (stored:StoredRound p A base j s) (ctl:RoundControls p s) (pc:s.pc=0)
    (obs:RoundObservation p A base j s ready sel) (flag:sel.indices 114016=2):
    ∃ (t G:ℕ) (f:MachineState) (D:SourceData p.n 1 1),
      execute (currentNumerators sch) t s=some f ∧ Halted (currentNumerators sch) f ∧
      t≤(NLARootOldPoleOuterProduct.coefficient q R+3000)*(p.n+1)^2+12 ∧
      NumeratorInputs D G f ∧ G=f.indices 31 ∧ D.X₀=physicalX p.n s ∧ D.W₀=physicalW p.n s ∧
      D.eigenvals=physicalValues p.n s ∧ D.B=readMatrix f.memory (f.indices 21) p.n ∧
      D.F=core (f.registers 106165) ∧ D.H=H p ∧ frob (D.B-physicalB p.n s)≤eta p ∧
      (1-1/(500*(p.n:ℝ)^3))*‖(physicalB p.n s).charpoly.discr‖≤‖D.B.charpoly.discr‖ ∧
      8*G0 p≤‖D.B.charpoly.discr‖ ∧
      (∃ u:MachineState,Result q R (starterInput s) u ∧ f.memory=u.memory ∧ f.registers=u.registers ∧
        (∀ k,k∉[181215,181210,181211,181212,181213] → f.indices k=u.indices k)) :=by
  obtain ⟨u,a,runA,hA,res,time⟩:=execute_starter_on_current sch hq stored ctl pc
  obtain ⟨D,B,X,W,P,qv,sv,coreW,Hh,_,_,move,keep,floor,span⟩:=actual_current_source obs flag ctl res
  let a0:MachineState:={a with pc:=0}
  obtain ⟨g,runB,hB,data,mem,regs,ind⟩:=save_current_flat_numerators D a0 rfl qv sv span
  let f:=relocateState (startAtReference sch).length g
  have nf:NumeratorInputs D (a.indices 31) f:=data.transport (g:=f) (fun _ _=>rfl) (fun _ _=>rfl)
  refine ⟨_,_,f,D,execute_sequence _ _ _ _ _ _ _ runA hA runB,halted_sequence _ _ _ hB,?_,nf,
    (ind 31 (by decide)).symm,X,W,P,?_,?_,Hh,move,keep,floor,⟨a,res,mem,regs,ind⟩⟩
  · change u+1+5≤_;omega
  · change D.B=readMatrix g.memory (g.indices 21) p.n
    rw [mem,ind 21 (by decide)];exact B
  · change D.F=core (g.registers 106165)
    rw [regs];exact coreW
end NLARootBatch.ReferenceStarter
end
