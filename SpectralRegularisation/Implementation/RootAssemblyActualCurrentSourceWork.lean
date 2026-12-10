module

public import SpectralRegularisation.Implementation.RootInstalledArrayViewsWork
public import SpectralRegularisation.Implementation.RootAssemblyCurrentStarterExecutionWork
public import SpectralRegularisation.Implementation.RootAssemblyCurrentStarterReadbackWork
public import SpectralRegularisation.Implementation.RootAssemblyObservedStarterDataWork
public import SpectralRegularisation.Implementation.RootAssemblyCurrentFlatNumeratorStoreWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace NLARootBatch.ReferenceStarter
open DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootOldPoleInitialRuntime NLARootOldPoleOneColumn NLARootOldPoleInitialGeometry
  NLARootOldPoleInitialSource NLAMatrixMemoryRefinement NLAIndividualMatrixVector
  NLAResolventTrueVectors NLARootOldPoleFrobenius Matrix

/-- One reached flag-two reference supplies the starter's entire physical
source. The old poles come from the live diagonalization and the two raw
numerator views are the same newly computed vector. -/
theorem actual_current_source {p:Parameters} {A base:CMatrix p.n} {j q R:ℕ} {s ready selected f:MachineState}
    (obs:RoundObservation p A base j s ready selected) (flag:selected.indices 114016=2)
    (ctl:RoundControls p s) (result:Result q R (starterInput s) f):
    ∃ D:SourceData p.n 1 1, D.B=readMatrix f.memory (f.indices 21) p.n ∧
      D.X₀=physicalX p.n s ∧ D.W₀=physicalW p.n s ∧ D.eigenvals=physicalValues p.n s ∧
      D.Q=column (readVector p.n f.memory (f.indices 17)) ∧ D.S=column (readVector p.n f.memory (f.indices 17)) ∧
      D.F=core (f.registers 106165) ∧ D.H=H p ∧
      D.γR=(fun _=>gram (starterInput s) f) ∧ D.γL=(fun _=>gram (starterInput s) f) ∧
      frob (D.B-physicalB p.n s)≤eta p ∧
      (1-1/(500*(p.n:ℝ)^3))*‖(physicalB p.n s).charpoly.discr‖≤‖D.B.charpoly.discr‖ ∧
      8*G0 p≤‖D.B.charpoly.discr‖ ∧ f.indices 17+2*p.n≤f.indices 31:=by
  let a:=starterInput s
  obtain ⟨bp,xp,wp,_,nw,_,lev,regs,mem,_⟩:=starter_routing s
  have dim:a.indices 0=p.n:=nw.trans obs.dimension
  obtain ⟨flat,unit,gra,lim,grm,mat,coreword,span⟩:=starter_readbacks result dim
  obtain ⟨D,B,X,W,P,qr,sl,Fh,Hh,gr,gl,move,keep,floor⟩:=observed_starter_source_data obs flag _ _ _
    result.scale_positive flat unit gra lim grm
  rw [mem,bp,xp,wp,lev,regs,ctl.level,ctl.delta,ctl.radius] at mat
  rw [mem,xp,wp,lev,regs,ctl.level,ctl.delta,ctl.radius] at coreword
  rw [NLARootInstalledArrayViews.matrix_words s (s.indices 120001) p.n,
    NLARootInstalledArrayViews.matrix_words s (s.indices 120002) p.n,
    NLARootInstalledArrayViews.matrix_words s (s.indices 120003) p.n] at mat
  rw [NLARootInstalledArrayViews.matrix_words s (s.indices 120002) p.n,
    NLARootInstalledArrayViews.matrix_words s (s.indices 120003) p.n] at coreword
  refine ⟨D,B.trans mat.symm,X,W,P,qr,sl,?_,Hh,gr,gl,move,keep,floor,span⟩
  rw [Fh,coreword]
  rfl
end NLARootBatch.ReferenceStarter
end
