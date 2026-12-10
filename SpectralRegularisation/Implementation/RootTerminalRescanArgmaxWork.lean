module

public import SpectralRegularisation.Implementation.RootTerminalSecondReturnWork
public import SpectralRegularisation.Implementation.RootTerminalScanWork

@[expose] public section

/-! A nonzero second count of a terminal branch selects a genuinely marked
label in the newly installed eigensystem. The same charged RAM argmax reads
the actual score words from the completed second scan. -/
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootLiteralFirstSelection
  NLAUniformMatrixScheduler NLABalancedRecoveryStageSequence NLARootTerminalDirection
  NLARootIndividualReference NLAIndividualReferenceSelector
open scoped Matrix.Norms.L2Operator

theorem terminal_rescan_argmax {p : Parameters} {A B E : CMatrix p.n} {b r s : MachineState}
    (h : TerminalRescan p A B E b r s) (small : p.n<1048576) (bad : s.indices 114013≠0) :
    ∃ (t : ℕ) (f : MachineState) (i : Fin p.n),
      execute scanProgram t {s with pc:=0}=some f ∧ Halted scanProgram f ∧
      t≤12*p.n+10 ∧ f.indices 4=i.val ∧ f.indices 0=p.n ∧ f.memory=s.memory ∧
      (∀ k,7≤k → f.indices k=s.indices k) ∧ (∀ j,5≤j → f.registers j=s.registers j) ∧
      (∀ k : Fin p.n,score r k≤score r i) ∧ (Qterm p)^2<score r i ∧
      Qterm p<‖basisProjector (physicalX p.n b) (physicalW p.n b) i‖ /
        NLASpectralBounds.nearestGap (physicalValues p.n b) i := by
  classical
  have hn:=p.order
  have dims:=h.output.cache.stable.dimension.trans h.dimension
  let prep : MachineState:={s with pc:=2,indices:=Function.update (Function.update s.indices 6 0) 5 (s.indices 114011)}
  have er : execute prepareScan 2 {s with pc:=0}=some prep:=by simp [execute,step,prepareScan,prep]
  have hr : Halted prepareScan prep:=rfl
  let v : ℕ→ℂ:=fun j=>NLAPolynomialDegree.readComplex s.memory (s.indices 114011) j
  have nv (k : Fin p.n) : ‖v k‖=score r k:=by
    have raw := h.output.cache.stable.score_words k (by rw [h.dimension];exact k.isLt)
    change ‖NLAPolynomialDegree.readComplex s.memory (s.indices 114011) k.val‖=score r k
    rw [h.output.cache.stable.score_pointer,raw,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
    rw [h.scores];positivity
  obtain ⟨t,u,j,run,halt,cost,jn,jout,_,maximal,_,memory,dim,_,indices,regs⟩:=
    NLAComplexArgmax.argmax_correct p.n (s.indices 114011) (by omega) v {prep with pc:=0} rfl
      (by simpa [prep] using dims) (by simp [prep]) (by intro k hk;exact ⟨rfl,rfl⟩)
  let i : Fin p.n:=⟨j,jn⟩
  have maxI (k : Fin p.n) : score r k≤score r i:=by rw [←nv k,←nv i];exact maximal k k.isLt
  have badCount' : badCount r≠0:=by rwa [←h.output.cache.stable.bad]
  let violations := (List.range (r.indices 0)).filter (fun k=>decide ((r.registers 114001)^2<score r k))
  have ne : violations≠[]:=by intro he;apply badCount';change violations.length=0;rw [he];rfl
  have member:=List.mem_filter.mp (List.head_mem ne)
  have valid : violations.head ne<p.n:=h.dimension ▸ (List.mem_range.mp member.1)
  let chosen : Fin p.n:=⟨violations.head ne,valid⟩
  have raw : (r.registers 114001)^2<score r chosen:=of_decide_eq_true member.2
  rw [h.threshold,if_pos small] at raw
  have vio:=raw.trans_le (maxI chosen)
  have sq:=vio
  rw [h.scores] at sq
  have gp:=(NLASpectralBounds.nearestGap_positive_attained_minimum _ h.installed.materialized.injective i
    (NLASpectralBounds.fin_has_other_index p.order i)).1
  refine ⟨_,_,i,execute_sequence _ _ _ _ _ _ _ er hr run,halted_sequence _ _ _ halt,
    by omega,jout,dim,memory,?_,regs,maxI,vio,?_⟩
  · intro k hk
    exact (indices k hk).trans (by simp [prep,Function.update_of_ne (by omega : k≠5),Function.update_of_ne (by omega : k≠6)])
  · exact (sq_lt_sq₀ (div_nonneg (by norm_num) p.radius_positive.le) (div_nonneg (norm_nonneg _) gp.le)).mp sq
end NLARootTerminalContinuation
end
