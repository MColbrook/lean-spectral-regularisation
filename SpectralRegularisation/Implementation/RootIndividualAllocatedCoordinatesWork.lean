module

public import SpectralRegularisation.Implementation.RootIndividualCoordinatePairWork
public import SpectralRegularisation.Implementation.RootIndividualCoordinateLayoutWork

@[expose] public section

/-! Execute the two allocator-directed normalizations from the
post-update calling convention, with no supplied floating-point scale. -/
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualCoordinateCall
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLABalancedRecoveryStageSequence
  NLAVectorProjectionEuclidean NLAPolynomialDegree NLAIndividualMatrixVector NLARootOldPoleOneColumn
  NLARootIndividualReference NLAIndividualCoordinateAdjustment NLANaturalIndexCode
open scoped Matrix.Norms.L2Operator

def allocated :=sequenceProgram (program layout) pair

structure Columns (n : ℕ) (s f : MachineState) : Prop where
  dim : f.indices 128310=n
  qptr : f.indices 128311=s.indices 31
  sptr : f.indices 128312=s.indices 31+2*n
  raw : f.indices 128313=s.indices 31+2*n+2*n
  scaled : f.indices 128314=s.indices 31+2*n+2*n+2
  ending : f.indices 128315=s.indices 31+2*n+2*n+4
  aa : 0<f.registers 128320
  bb : 0<f.registers 128321
  qdata : ∀ i : Fin n,readVector n f.memory (f.indices 128311) i=
    readVector n s.memory (s.indices 110012) i/(f.registers 128320:ℂ)
  sdata : ∀ i : Fin n,readVector n f.memory (f.indices 128312) i=
    readVector n s.memory (s.indices 126020) i/(f.registers 128321:ℂ)
  qwindow : (1/2:ℝ)≤‖column (readVector n f.memory (f.indices 128311))‖ ∧ ‖column (readVector n f.memory (f.indices 128311))‖≤1
  swindow : (1/2:ℝ)≤‖column (readVector n f.memory (f.indices 128312))‖ ∧ ‖column (readVector n f.memory (f.indices 128312))‖≤1
  high : ∀ i,90000 ≤ i → (i < 128310 ∨ 128319 < i) → f.indices i=s.indices i
  reals : ∀ i,79 ≤ i → i≠128320 → i≠128321 → f.registers i=s.registers i
  memory : ∀ i,i < s.indices 31 ∨ s.indices 31+2*n+2*n ≤ i → f.memory i=s.memory i

theorem allocated_columns (s : MachineState) (pc : s.pc=0) (n : ℕ) (hn : s.indices 0=n) (pos : 0<n)
    (src : s.indices 110012+2*n ≤ s.indices 31) (src' : s.indices 126020+2*n ≤ s.indices 31)
    (nz : ∀ i : Fin n,readVector n s.memory (s.indices 110012) i≠0 ∧ readVector n s.memory (s.indices 126020) i≠0) :
    ∃ t f,execute allocated t s=some f ∧ Halted allocated f ∧
      t≤27+2*NLAVectorNormalizationProgram.clock n ∧ Columns n s f := by
  let b:=prepared s
  let c:={b with pc:=0}
  have m : c.memory=s.memory:=run_memory _ _
  have rs : c.registers=s.registers:=run_reals _ _
  obtain ⟨dim,xp,yp,rp,sp,ep⟩:=layout_words s
  rw [hn] at dim yp rp sp ep
  have xx : c.indices 110012=s.indices 110012:=layout_frame s 110012 (Or.inl (by decide))
  have yy : c.indices 126020=s.indices 126020:=layout_frame s 126020 (Or.inl (by decide))
  obtain ⟨t,d,ed,hd,ct,a,bv,qout,sout,qw,sw,ii,rr,mm⟩:=normalized_pair c rfl n dim pos
    (by change c.indices 110012+2*n ≤ (prepared s).indices 128311;rw [xx,xp];exact src)
    (by change c.indices 126020+2*n ≤ (prepared s).indices 128311;rw [yy,xp];exact src')
    (by change (prepared s).indices 128311+2*n ≤ (prepared s).indices 128312;rw [xp,yp])
    (by rw [xx,yy,m];exact nz)
  let f:=relocateState (program layout).length d
  have layoutEx:=program_correct layout s pc
  refine ⟨9+1+t,f,execute_sequence _ _ _ _ _ _ _ layoutEx.1 layoutEx.2.1 ed,halted_sequence _ _ _ hd,by omega,?_⟩
  have get (i : ℕ) (hi : 90000 ≤ i) : f.indices i=(prepared s).indices i:=ii i hi
  refine ⟨(get _ (by decide)).trans dim,(get _ (by decide)).trans xp,(get _ (by decide)).trans yp,
    (get _ (by decide)).trans rp,(get _ (by decide)).trans sp,(get _ (by decide)).trans ep,a,bv,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    rw [get _ (by decide)]
    change readVector n d.memory (c.indices 128311) i=_/(d.registers 128320:ℂ)
    simpa only [xx,m] using qout i
  · intro i
    rw [get _ (by decide)]
    change readVector n d.memory (c.indices 128312) i=_/(d.registers 128321:ℂ)
    simpa only [yy,m] using sout i
  · rw [get _ (by decide)];exact qw
  · rw [get _ (by decide)];exact sw
  · intro i hi avoid
    exact (get i hi).trans (layout_frame s i avoid)
  · intro i hi e1 e2
    exact (rr i hi e1 e2).trans (congrFun rs i)
  · intro i hi
    apply Eq.trans (mm i _) (congrFun m i)
    change i < (prepared s).indices 128311 ∨ (prepared s).indices 128312+2*n ≤ i
    rwa [xp,yp]

end NLARootIndividualCoordinateCall
end
