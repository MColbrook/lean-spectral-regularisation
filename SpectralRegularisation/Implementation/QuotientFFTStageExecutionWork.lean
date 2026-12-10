module

public import SpectralRegularisation.Implementation.QuotientFFTStageBodyWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientFFTStageExecution
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAQuotientFFTStageProgram NLAQuotientFFTStageCalls NLAQuotientFFTStageCached
open NLAQuotientFFTStageGeometry NLAQuotientFFTStageInvariant NLAQuotientFFTStageBody

/-- A static code certificate. The whole endpoint instantiates this with the
root lane's proved fixed fused program, before every runtime input. -/
def KernelCorrect (leaf : Program) : Prop :=
  ∀D shift left right low high : ℕ,∀s : MachineState,s.pc=0 →
    s.indices 62000=D → s.indices 62001=shift → s.indices 62002=left →
    s.indices 62003=right → s.indices 62004=low → s.indices 62005=high → shift ≤ D →
    (low+2*D ≤ left ∨ left+2*D ≤ low) → (low+2*D ≤ right ∨ right+2*D ≤ low) →
    (high+2*D ≤ left ∨ left+2*D ≤ high) → (high+2*D ≤ right ∨ right+2*D ≤ high) →
    (low+2*D ≤ high ∨ high+2*D ≤ low) →
    ∃ticks,∃final,execute leaf ticks s=some final ∧ Halted leaf final ∧
      ticks ≤ 32*D+5 ∧ ButterflyResult D shift left right low high s final

theorem leaf_separations (D M g step source output t j : ℕ)
    (hcap : step*(g*M) ≤ D)
    (hsep : source+bufferWords D M g ≤ output ∨ output+bufferWords D M g ≤ source)
    (ht : t < g) (hj : j < M) :
    step*(g*j) ≤ D ∧
    ((output+(t*(2*M)+j)*(2*D))+2*D ≤ source+(t*M+j)*(2*D) ∨
      (source+(t*M+j)*(2*D))+2*D ≤ output+(t*(2*M)+j)*(2*D)) ∧
    ((output+(t*(2*M)+j)*(2*D))+2*D ≤ source+((t+g)*M+j)*(2*D) ∨
      (source+((t+g)*M+j)*(2*D))+2*D ≤ output+(t*(2*M)+j)*(2*D)) ∧
    ((output+(t*(2*M)+j+M)*(2*D))+2*D ≤ source+(t*M+j)*(2*D) ∨
      (source+(t*M+j)*(2*D))+2*D ≤ output+(t*(2*M)+j+M)*(2*D)) ∧
    ((output+(t*(2*M)+j+M)*(2*D))+2*D ≤ source+((t+g)*M+j)*(2*D) ∨
      (source+((t+g)*M+j)*(2*D))+2*D ≤ output+(t*(2*M)+j+M)*(2*D)) ∧
    ((output+(t*(2*M)+j)*(2*D))+2*D ≤ output+(t*(2*M)+j+M)*(2*D) ∨
      (output+(t*(2*M)+j+M)*(2*D))+2*D ≤ output+(t*(2*M)+j)*(2*D)) := by
  have idx:=vector_indices M g t j ht hj
  refine ⟨(Nat.mul_le_mul_left step (Nat.mul_le_mul_left g (Nat.le_of_lt hj))).trans hcap,
    separated_vectors D (2*g*M) source output _ _ idx.1 idx.2.2.1 hsep,
    separated_vectors D (2*g*M) source output _ _ idx.2.1 idx.2.2.1 hsep,
    separated_vectors D (2*g*M) source output _ _ idx.1 idx.2.2.2 hsep,
    separated_vectors D (2*g*M) source output _ _ idx.2.1 idx.2.2.2 hsep,Or.inl ?_⟩
  exact separated_destinations D M output _ (by omega)

theorem iteration_execution (leaf : Program) (hLeaf : KernelCorrect leaf)
    (D M g step source output t j : ℕ) (initial s : MachineState)
    (hp : s.pc=address leaf 4) (hcap : step*(g*M) ≤ D)
    (hsep : source+bufferWords D M g ≤ output ∨ output+bufferWords D M g ≤ source)
    (ht : t < g) (hj : j < M) (h : Invariant D M g step source output initial t j s) :
    ∃ticks,∃final,execute (stageProgram leaf) ticks s=some final ∧ ticks ≤ 32*D+23 ∧
      final.pc=address leaf 6 ∧ final.indices 55207=j ∧ final.indices 55201=M ∧
      final.indices 55291=1 ∧ Invariant D M g step source output initial t (j+1)
        (countedLoopBump final 55207 55291 (address leaf 3)) := by
  let mid:=prepared leaf 4 5 leafAssignments s
  have hMid : Invariant D M g step source output initial t j mid :=
    prepared_invariant leaf 4 5 D M g step source output t j leafAssignments
      (Or.inr (Or.inr rfl)) initial s h (leaf_cached D M g step source output t j s h.cached)
  have hRunMid : execute (stageProgram leaf) (leafAssignments.length+1) s=some mid :=
    setup_execution leaf 4 5 leafAssignments (by decide) rfl s hp
  have hReady : mid.indices 62000=D ∧ mid.indices 62001=step*(g*j) ∧
      mid.indices 62002=source+(t*M+j)*(2*D) ∧
      mid.indices 62003=source+((t+g)*M+j)*(2*D) ∧
      mid.indices 62004=output+(t*(2*M)+j)*(2*D) ∧
      mid.indices 62005=output+(t*(2*M)+j+M)*(2*D) := by
    simpa only [mid,prepared_indices] using leaf_ready D M g step source output t j s h.cached
  have sep:=leaf_separations D M g step source output t j hcap hsep ht hj
  obtain ⟨ticks,f,he,hh,hTicks,hF⟩:=hLeaf D (step*(g*j))
    (source+(t*M+j)*(2*D)) (source+((t+g)*M+j)*(2*D))
    (output+(t*(2*M)+j)*(2*D)) (output+(t*(2*M)+j+M)*(2*D)) {mid with pc:=0} rfl
    hReady.1 hReady.2.1 hReady.2.2.1 hReady.2.2.2.1 hReady.2.2.2.2.1 hReady.2.2.2.2.2
    sep.1 sep.2.1 sep.2.2.1 sep.2.2.2.1 sep.2.2.2.2.1 sep.2.2.2.2.2
  let result:=callResult leaf 5 6 f
  have hRunLeaf : execute (stageProgram leaf) (ticks+1) mid=some result :=
    execute_call leaf 5 6 leaf (by decide) rfl mid f rfl ticks he hh
  have hFC : ButterflyResult D (step*(g*j))
      (source+(t*M+j)*(2*D)) (source+((t+g)*M+j)*(2*D))
      (output+(t*(2*M)+j)*(2*D)) (output+(t*(2*M)+j+M)*(2*D)) {mid with pc:=0} result :=
    ⟨hF.plus,hF.minus,hF.memoryFrame,hF.indices,hF.reals⟩
  have hZero : Invariant D M g step source output initial t j {mid with pc:=0} :=
    pc_invariant D M g step source output t j 0 initial mid hMid
  have hCached : Cached D M g step source output t j result :=
    butterfly_cached D M g step source output t j _ _ _ _ _ _ _ hZero.cached hFC
  refine ⟨(leafAssignments.length+1)+(ticks+1),result,?_,?_,rfl,hCached.inner_eq,
    hCached.width_eq,hCached.one_eq,body_invariant leaf D M g step source output t j
      initial _ _ hcap hsep ht hj hZero hFC⟩
  · rw [execute_add,hRunMid,Option.bind_some,hRunLeaf]
  · have hlen : leafAssignments.length=16:=rfl
    omega

end NLAQuotientFFTStageExecution
