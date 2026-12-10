module

public import SpectralRegularisation.Implementation.RootAdoptionGeometryBridgeWork
public import SpectralRegularisation.Implementation.RootOldPoleMatchedSourceWork

@[expose] public section

/-! Match the physical implicit-root solver to an arbitrary represented
low-rank source. The true roots are relabelled after the actual execution. -/
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix Polynomial DeterministicSpectralRegularisation NLAResolventTrueVectors
  NLARootLocalStagePotential NLALocalIterationImplicitReference
open scoped BigOperators Matrix.Norms.L2Operator

theorem matched_for_represented {r s : ℕ} (a : MachineState) (p : Parameters)
    (D : SourceData (order a) r s) (geo : Geometry a) (hn : order a=p.n)
    (hL : a.indices 91010=p.L) (originalH : D.H=H p) (mat : D.B=currentMatrix a) :
    ∃ (t : ℕ) (f : MachineState) (R : SourceData (order a) r s),
      execute NLARootAdoptionRoot.rootProgram t {a with pc:=0}=some f ∧ Halted NLARootAdoptionRoot.rootProgram f ∧
      (t:ℝ)≤NLARootAdoptionRoot.timeBudget {a with pc:=0} ∧
      Result (NLARootAdoptionPrecisionProgram.prepared {a with pc:=0}) f ∧
      f.indices 4500=2*NLALocalIterationRootPrecisionProgram.requestedBits p.n p.L ∧
      R.B=D.B ∧ R.X₀=D.X₀ ∧ R.W₀=D.W₀ ∧ R.eigenvals=D.eigenvals ∧ R.Q=D.Q ∧ R.F=D.F ∧ R.S=D.S ∧
      R.H=D.H ∧ R.γR=D.γR ∧ R.γL=D.γL ∧
      ∀ i,‖NLAPolynomialDegree.readComplex f.memory (f.indices 96081) i.val-R.μ i‖≤eta p*(R.H⁻¹)^(100*(order a)) := by
  let b:={a with pc:=0}
  have g : Geometry b := {geo with}
  obtain ⟨t,f,ex,halt,_,result,prec,clock,rts,fac,_,fine⟩:=NLARootAdoptionRoot.rootProgram_matched_for_paper_adoption
    b rfl g p hn hL
  have facD : D.B.charpoly=∏ i,(X-C (rts i)):=mat ▸ fac
  obtain ⟨R,er,eb,exx,ew,el,eq,ef,es,eh,egr,egl⟩:=NLARootOldPoleMatchedSource.exists_aligned_source D rts facD
  refine ⟨t,f,R,ex,halt,clock,result,prec,eb,exx,ew,el,eq,ef,es,eh,egr,egl,?_⟩
  intro i
  rw [er,eh,originalH]
  simpa only [←hn] using fine i

end NLARootIndividualReference
end
