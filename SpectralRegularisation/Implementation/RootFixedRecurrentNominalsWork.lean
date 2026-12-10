module

public import SpectralRegularisation.Implementation.RootSecondTerminalNominalWork
public import SpectralRegularisation.Implementation.RootFixedRecurrentEstimatesWork
public import SpectralRegularisation.Implementation.RootSecondTerminalEnergyEstimatesWork
public import SpectralRegularisation.Implementation.RootTerminalSourceNominalsWork
public import SpectralRegularisation.Implementation.RootInstalledArrayViewsWork
public import SpectralRegularisation.Implementation.RootRecurrentSelectorFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootLiteralFirstSelection
  NLAUniformMatrixScheduler NLABalancedRecoveryStageSequence NLARootTerminalDirection NLARootTerminalNominal
  NLARootRecurrentSelector NLARootIndividualReference NLAIndividualCoordinateAdjustment NLAIndividualMatrixVector
  NLANaturalIndexCode NLARootInstalledArrayViews
open scoped Matrix.Norms.L2Operator

theorem fixed_recurrent_nominals {p : Parameters} {A B E : CMatrix p.n} {b r s : MachineState}
    (fit : InstalledNorms p b) (h : TerminalRescan p A B E b r s) (frame : Frame b s) (small : p.n<1048576) (bad : s.indices 114013≠0)
    (words : ∀ i : Fin p.n,
      NLAPolynomialDegree.readComplex s.memory (s.indices 114002) i.val=(columnNormSq p.n b i:ℂ) ∧
      NLAPolynomialDegree.readComplex s.memory (s.indices 114003) i.val=(rowNormSq p.n b i:ℂ)) :
    ∃ (ticks : ℕ) (f : MachineState) (i : Fin p.n),
      execute recurringNominals ticks {s with pc:=0}=some f ∧ Halted recurringNominals f ∧
      ticks≤178*p.n+16*recurringBits p+234 ∧
      Qterm p<‖basisProjector (matrix p.n s 120002) (matrix p.n s 120003) i‖ /
        NLASpectralBounds.nearestGap (nodes p.n s) i ∧ SourceNominals p.n s f i := by
  let n:=p.n
  obtain ⟨q,v,i,eqv,hv,qc,vm,vi,vn,vk,_,violate,wl,wu,xl,xu⟩:=fixed_recurrent_estimates fit h small bad words
  obtain ⟨_,_,xe,we,le⟩:=read_after_selector frame h.installed.spans
  have x0 : matrix n s 120002=physicalX n b:=(matrix_words s (s.indices 120002) n).trans xe
  have w0 : matrix n s 120003=physicalW n b:=(matrix_words s (s.indices 120003) n).trans we
  have l0 : nodes n s=physicalValues n b:=le
  rw [←x0,←w0,←l0] at violate
  rw [←w0] at wl wu
  rw [←x0] at xl xu
  have wx : matrix n s 120003*matrix n s 120002=1:=by rw [w0,x0];exact h.installed.materialized.left_inverse
  have xspan : s.indices 120002+2*(n*n) ≤ s.indices 31:=by
    rw [frame.ports _ (by decide)];simpa only [Nat.mul_assoc] using h.installed.spans.right.trans frame.grows
  have wspan : s.indices 120003+2*(n*n) ≤ s.indices 31:=by
    rw [frame.ports _ (by decide)];simpa only [Nat.mul_assoc] using h.installed.spans.inverse.trans frame.grows
  let v0:={v with pc:=0}
  let a:=run cache v0
  have ec:=program_correct cache v0 rfl
  have ma : a.memory=s.memory := (run_memory _ _).trans vm
  have ra : a.registers=v.registers:=run_reals _ _
  have xptr:=vk 120002 (by decide) (by decide) (by decide) (by decide)
  have wptr:=vk 120003 (by decide) (by decide) (by decide) (by decide)
  have top:=vk 31 (by decide) (by decide) (by decide) (by decide)
  have bptr:=vk 120001 (by decide) (by decide) (by decide) (by decide)
  have lptr:=vk 120004 (by decide) (by decide) (by decide) (by decide)
  have wtptr:=vk 114012 (by decide) (by decide) (by decide) (by decide)
  have ports : a.indices 129020=n ∧ a.indices 129021=i.val ∧ a.indices 129022=s.indices 120002 ∧
      a.indices 129023=s.indices 120003 ∧ a.indices 129024=s.indices 31 ∧
      a.indices 129025=s.indices 120001 ∧ a.indices 129026=s.indices 120004 ∧ a.indices 129027=s.indices 114012 := by
    simp [a,v0,n,run,cache,applyAssignment,destination,value,vi,vn,xptr,wptr,top,bptr,lptr,wtptr]
  obtain ⟨an,ai,ax,aw,af,ab,al,atb⟩:=ports
  have pr:=one_le_basisProjector_norm (matrix n s 120002) (matrix n s 120003) wx i
  rw [NLAIndividualCoordinateAdjustment.projector_sqrt_norm] at pr
  change 1≤length ((matrix n s 120003) i)*length (fun j=>matrix n s 120002 j i) at pr
  have pos (y z : ℝ) (yz : 1≤y*z) (yn : 0≤y) : 0<y :=
    lt_of_le_of_ne yn (by intro e;rw [←e,zero_mul] at yz;norm_num at yz)
  have wp := (pos _ _ pr (Real.sqrt_nonneg _)).trans_le wl
  have xp := (pos _ _ (by rwa [mul_comm] at pr) (Real.sqrt_nonneg _)).trans_le xl
  let a0:={a with pc:=0}
  have hn : 1≤n:=by have hh:=p.order;dsimp only [n];omega
  obtain ⟨z,b,eb,hb,zc,bm,bi,br,bw,bx⟩:=pair_correct n hn i (s.indices 120002) (s.indices 120003)
    (s.indices 31) _ _ a0 rfl an ai ax aw af (congrFun ra 129031) (congrFun ra 129032)
    xspan wspan wp xp
  have run1:=execute_sequence _ _ _ _ _ _ _ (show execute (program cache) 9 v0=some a from ec.1) ec.2.1 eb
  have halt1:=halted_sequence (program cache) pairProgram _ hb
  have xr : b.registers 129032=v.registers 129032:=(br _ (by decide)).trans (congrFun ra _)
  have wr : b.registers 129031=v.registers 129031:=(br _ (by decide)).trans (congrFun ra _)
  refine ⟨q+1+(9+1+z),_,i,execute_sequence _ _ _ _ _ _ _ eqv hv run1,halted_sequence _ _ _ halt1,
    by omega,violate,?_⟩
  refine ⟨(bi _ (by decide)).trans an,(bi _ (by decide)).trans ai,(bi _ (by decide)).trans ax,
    (bi _ (by decide)).trans aw,(bi _ (by decide)).trans af,(bi _ (by decide)).trans ab,
    (bi _ (by decide)).trans al,(bi _ (by decide)).trans atb,
    fun k hk=>(bm k hk).trans (congrFun ma k),wr ▸ wl,wr ▸ wu,xr ▸ xl,xr ▸ xu,?_,?_⟩
  · change readVector n b.memory _=nominal _ (b.registers 129031)
    rw [wr,bw]
    change nominal ((NLAMatrixMemoryRefinement.readMatrix a.memory _ n) i) _=_
    rw [ma];rfl
  · change readVector n b.memory _=nominal _ (b.registers 129032)
    rw [xr,bx]
    change nominal (fun j=>NLAMatrixMemoryRefinement.readMatrix a.memory _ n j i) _=_
    rw [ma];rfl
end NLARootTerminalContinuation
end
