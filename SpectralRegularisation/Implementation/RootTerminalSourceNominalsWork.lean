module

public import SpectralRegularisation.Implementation.RootTerminalNominalsWork

@[expose] public section

/-! Original flag-three state to concrete nominal direction words. The
source scan, the two norm estimates, and both strided matrix reads are
the same executions that supply the witnesses below. -/
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalNominal
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLABalancedRecoveryStageSequence
  NLANaturalIndexCode NLAIndividualMatrixVector NLARootTerminalDirection NLARootLiteralFirstSelection
  NLARootLocalStagePotential NLARootFirstIndividualUpdate
open scoped Matrix.Norms.L2Operator

def cache : List Assignment := [.literal 6 0,.add 129020 0 6,.add 129021 4 6,.add 129022 120002 6,
  .add 129023 120003 6,.add 129024 31 6,.add 129025 120001 6,.add 129026 120004 6,.add 129027 114012 6]

def sourceNominals : Program :=
  sequenceProgram NLARootTerminalNorm.sourceProgram (sequenceProgram (program cache) pairProgram)

structure SourceNominals (n : ℕ) (s f : MachineState) (i : Fin n) : Prop where
  cached_n : f.indices 129020=n
  cached_i : f.indices 129021=i
  cached_X : f.indices 129022=s.indices 120002
  cached_W : f.indices 129023=s.indices 120003
  cached_front : f.indices 129024=s.indices 31
  cached_B : f.indices 129025=s.indices 120001
  cached_nodes : f.indices 129026=s.indices 120004
  cached_weights : f.indices 129027=s.indices 114012
  original_words : ∀ k,k<s.indices 31 → f.memory k=s.memory k
  row_lower : length ((matrix n s 120003) i)≤f.registers 129031
  row_upper : f.registers 129031≤(101/100)*length ((matrix n s 120003) i)
  col_lower : length (fun j=>matrix n s 120002 j i)≤f.registers 129032
  col_upper : f.registers 129032≤(101/100)*length (fun j=>matrix n s 120002 j i)
  row_words : readVector n f.memory (s.indices 31+4*n) =
    nominal ((matrix n s 120003) i) (f.registers 129031)
  col_words : readVector n f.memory (s.indices 31+8*n) =
    nominal (fun j=>matrix n s 120002 j i) (f.registers 129032)

theorem source_nominals {n : ℕ} {A : CMatrix n} {δ : ℝ} {seed : Program}
    {p : Parameters} {s : MachineState} (h : Result n A δ seed p s) (flag : s.indices 120190=3) :
    ∃ (ticks : ℕ) (f : MachineState) (i : Fin n), execute sourceNominals ticks {s with pc:=0}=some f ∧
      Halted sourceNominals f ∧ ticks≤178*n+16*basisExponent n p.L+230 ∧
      Qterm p<‖basisProjector (matrix n s 120002) (matrix n s 120003) i‖ /
        NLASpectralBounds.nearestGap (nodes n s) i ∧ SourceNominals n s f i := by
  obtain ⟨q,v,i,eqv,hv,qc,vm,vi,vn,vk,_,violate,wl,wu,xl,xu⟩:=NLARootTerminalNorm.source_estimates h flag
  let v0:={v with pc:=0}
  let a:=run cache v0
  have ec:=program_correct cache v0 rfl
  have ma : a.memory=s.memory := (run_memory _ _).trans vm
  have ra : a.registers=v.registers:=run_reals _ _
  have xptr:=vk 120002 (by decide) (by decide)
  have wptr:=vk 120003 (by decide) (by decide)
  have top:=vk 31 (by decide) (by decide)
  have bptr:=vk 120001 (by decide) (by decide)
  have lptr:=vk 120004 (by decide) (by decide)
  have wtptr:=vk 114012 (by decide) (by decide)
  have ports : a.indices 129020=n ∧ a.indices 129021=i.val ∧ a.indices 129022=s.indices 120002 ∧
      a.indices 129023=s.indices 120003 ∧ a.indices 129024=s.indices 31 ∧
      a.indices 129025=s.indices 120001 ∧ a.indices 129026=s.indices 120004 ∧ a.indices 129027=s.indices 114012 := by
    simp [a,v0,run,cache,applyAssignment,destination,value,vi,vn,xptr,wptr,top,bptr,lptr,wtptr]
  obtain ⟨an,ai,ax,aw,af,ab,al,atb⟩:=ports
  have pr:=one_le_basisProjector_norm (matrix n s 120002) (matrix n s 120003) h.reference.inverse.2 i
  rw [NLAIndividualCoordinateAdjustment.projector_sqrt_norm] at pr
  change 1≤length ((matrix n s 120003) i)*length (fun j=>matrix n s 120002 j i) at pr
  have pos (y z : ℝ) (yz : 1≤y*z) (yn : 0≤y) : 0<y :=
    lt_of_le_of_ne yn (by intro e;rw [←e,zero_mul] at yz;norm_num at yz)
  have wp := (pos _ _ pr (Real.sqrt_nonneg _)).trans_le wl
  have xp := (pos _ _ (by rwa [mul_comm] at pr) (Real.sqrt_nonneg _)).trans_le xl
  let a0:={a with pc:=0}
  have hn : 1≤n:=by have hh:=h.parameter_n ▸ p.order;omega
  obtain ⟨z,b,eb,hb,zc,bm,bi,br,bw,bx⟩:=pair_correct n hn i (s.indices 120002) (s.indices 120003)
    (s.indices 31) _ _ a0 rfl an ai ax aw af (congrFun ra 129031) (congrFun ra 129032)
    h.reference.x_span h.reference.w_span wp xp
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
end NLARootTerminalNominal
end
