module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorPositiveProgramWork
public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorUpdateGeometryWork

@[expose] public section

/-! Actual positive branch through normalized residual, recomputed flag
and one changed coefficient. Strict source positivity and j<r are explicit
internal branch obligations. No rank or normalization value is supplied. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorPositiveExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler NLAPolynomialDegree
open NLALocalIterationLowNumeratorCore NLALocalIterationLowNumeratorPositiveProgram
open NLALocalIterationLowNumeratorUpdateGeometry

structure Result (original : MachineState) (j q : ℕ) (initial final : MachineState) : Prop extends Core original j q final where
  scale_positive : 0 < final.registers 70*final.registers 78
  words : ∀ i : Fin (original.indices 0),readComplex final.memory
    (NLALocalIterationLowNumeratorLayout.normalized (original.indices 0) (original.indices 1) (original.indices 31)) i.val=
      readComplex initial.memory (NLALocalIterationLowNumeratorLayout.residual (original.indices 0) (original.indices 1) (original.indices 31)) i.val /
        ((final.registers 70*final.registers 78:ℝ):ℂ)
  flag_actual : final.memory (NLALocalIterationLowNumeratorLayout.norms (original.indices 0) (original.indices 1) (original.indices 31)+j)=
    NLAVectorSquaredSumProgram.value (original.indices 0) 1
      (NLALocalIterationLowNumeratorLayout.normalized (original.indices 0) (original.indices 1) (original.indices 31)) final.memory
  flag_window : (64/81:ℝ) <= final.memory
      (NLALocalIterationLowNumeratorLayout.norms (original.indices 0) (original.indices 1) (original.indices 31)+j) ∧
    final.memory (NLALocalIterationLowNumeratorLayout.norms (original.indices 0) (original.indices 1) (original.indices 31)+j) <= 1
  projection_words : ∀ k : Fin (original.indices 1),readComplex final.memory
    (NLALocalIterationLowNumeratorLayout.projection (original.indices 0) (original.indices 1) (original.indices 31)) k.val=
      if k.val=j then ((final.registers 70*final.registers 78:ℝ):ℂ) else readComplex initial.memory
        (NLALocalIterationLowNumeratorLayout.projection (original.indices 0) (original.indices 1) (original.indices 31)) k.val
  memory : ∀ a,(a < NLALocalIterationLowNumeratorLayout.normalized (original.indices 0) (original.indices 1) (original.indices 31) ∨
      NLALocalIterationLowNumeratorLayout.normalized (original.indices 0) (original.indices 1) (original.indices 31)+2*original.indices 0 <= a) →
    a≠NLALocalIterationLowNumeratorLayout.norms (original.indices 0) (original.indices 1) (original.indices 31)+j →
    a≠NLALocalIterationLowNumeratorLayout.projection (original.indices 0) (original.indices 1) (original.indices 31)+2*j →
    a≠NLALocalIterationLowNumeratorLayout.projection (original.indices 0) (original.indices 1) (original.indices 31)+2*j+1 → final.memory a=initial.memory a
  indices : ∀ i,Outside i → final.indices i=initial.indices i
  registers : ∀ i,83 <= i → final.registers i=initial.registers i

theorem result_output_pc {original initial final : MachineState} {j q : ℕ}
    (h : Result original j q initial final) (pc : ℕ) : Result original j q initial {final with pc:=pc} :=
  ⟨h.toCore.output_pc pc,h.scale_positive,h.words,h.flag_actual,h.flag_window,h.projection_words,h.memory,h.indices,h.registers⟩

theorem positiveProgram_correct (original : MachineState) (j q : ℕ) (initial : MachineState)
    (hp : initial.pc=0) (h : Core original j q initial) (hj : j < original.indices 1)
    (hPositive : 0 < NLAVectorSquaredSumProgram.value (original.indices 0) 1
      (NLALocalIterationLowNumeratorLayout.residual (original.indices 0) (original.indices 1) (original.indices 31)) initial.memory) :
    ∃ ticks final,execute positiveProgram ticks initial=some final ∧ Halted positiveProgram final ∧
      ticks <= clock (original.indices 0) ∧ Result original j q initial final := by
  let d:=original.indices 0
  let r:=original.indices 1
  let F:=original.indices 31
  let D:=NLALocalIterationLowNumeratorLayout.normalized d r F
  let N:=NLALocalIterationLowNumeratorLayout.norms d r F
  let P:=NLALocalIterationLowNumeratorLayout.projection d r F
  obtain ⟨tn,n,heN,htN,hN⟩:=NLALocalIterationLowNumeratorNormalizeCalls.normalizeChain_correct original j q initial h hPositive
  obtain ⟨ts,s,heS,htS,hS⟩:=NLALocalIterationLowNumeratorNormalizeCalls.squareChain_correct original j q n hN.toCore
  let w:=NLALocalIterationLowNumeratorNormalizeStore.ready N P j s
  obtain ⟨heW,hhW⟩:=NLALocalIterationLowNumeratorNormalizeStore.store_correct rfl (hS.toCore.output_pc 0)
  have hCore : Core original j q w:=NLALocalIterationLowNumeratorNormalizeStore.ready_core N P hS.toCore
  have hNormLt : N+j < P:=norm_flag_before_projection d r F j hj
  have hPD : P+2*r <= D:=projection_before_normalized d r F
  have hPLt : P+2*j < D:=by omega
  have hPILt : P+2*j+1 < D:=by omega
  have hNLt : N+j < D:=by omega
  have hStoreAfter : ∀ a,D <= a → w.memory a=s.memory a := by
    intro a ha
    exact NLALocalIterationLowNumeratorNormalizeStore.ready_memory N P j s a (by omega) (by omega) (by omega)
  have hScalars:=NLALocalIterationLowNumeratorNormalizeStore.ready_scalars N P j s
  have h70 : w.registers 70=n.registers 70:=hScalars.2.1.trans hS.first_factor
  have h78 : w.registers 78=n.registers 78:=hScalars.2.2.trans hS.second_factor
  have hWordAfter (i : ℕ) : readComplex w.memory D i=readComplex n.memory D i := by
    apply Complex.ext
    · exact (hStoreAfter _ (by omega)).trans (congrFun hS.memory _)
    · exact (hStoreAfter _ (by omega)).trans (congrFun hS.memory _)
  have hValue : NLAVectorSquaredSumProgram.value d 1 D w.memory=NLAVectorSquaredSumProgram.value d 1 D n.memory := by
    unfold NLAVectorSquaredSumProgram.value
    apply Finset.sum_congr rfl
    intro i hi
    rw [hStoreAfter _ (by omega),hStoreAfter _ (by omega),hS.memory]
  have hFlag : w.memory (N+j)=NLAVectorSquaredSumProgram.value d 1 D n.memory :=
    (NLALocalIterationLowNumeratorNormalizeStore.ready_flag N P j s hNormLt).trans hS.value
  have hPWord (k : Fin r) : readComplex s.memory P k.val=readComplex initial.memory P k.val := by
    rw [hS.memory]
    exact NLAGeneralRectangularProductWords.read_prefix n.memory initial.memory D P k.val
      (fun a ha=>hN.memory a (Or.inl ha)) (by omega)
  have hResult : Result original j q initial w := by
    refine ⟨hCore,?_,?_,hFlag.trans hValue.symm,?_,?_,?_,?_,?_⟩
    · rw [h70,h78]
      exact hN.scale_positive
    · intro i
      rw [hWordAfter i.val,h70,h78]
      exact hN.words i
    · rw [hFlag]
      exact hN.squared_window
    · intro k
      have hw:=NLALocalIterationLowNumeratorNormalizeStore.ready_projection N P j k.val s hNormLt
      rw [hPWord k] at hw
      have hw70 : w.registers 70=s.registers 70:=hScalars.2.1
      have hw78 : w.registers 78=s.registers 78:=hScalars.2.2
      change readComplex w.memory P k.val=if k.val=j then ((w.registers 70*w.registers 78:ℝ):ℂ) else readComplex initial.memory P k.val
      rw [hw70,hw78]
      exact hw
    · intro a ha hNa hPa hIa
      exact (NLALocalIterationLowNumeratorNormalizeStore.ready_memory N P j s a hNa hPa hIa).trans
        ((congrFun hS.memory a).trans (hN.memory a ha))
    · intro i hi
      exact (NLALocalIterationLowNumeratorNormalizeStore.ready_outside N P j s i hi).trans
        ((hS.indices i hi).trans (hN.indices i hi))
    · intro i hi
      exact (NLALocalIterationLowNumeratorNormalizeStore.ready_reals N P j s i hi).trans
        ((hS.registers i hi).trans (hN.registers i hi))
  let ticks:=tn+(ts+(9+1+0))
  have hStore : ChainExecution [NLALocalIterationLowNumeratorNormalizeProgram.storeProgram] s 10 w:=
    .cons _ [] s w w 9 0 heW hhW (.nil w)
  have hTrace : ChainExecution sources initial ticks w := by
    have ht:=NLALocalIterationLowNumeratorTraceAppend.append heN
      (NLALocalIterationLowNumeratorTraceAppend.append heS hStore)
    simpa only [sources,List.cons_append,List.nil_append] using ht
  refine ⟨ticks,{w with pc:=size},chain_executes initial w ticks hp hTrace,
    program_halted _ rfl,?_,result_output_pc hResult size⟩
  change tn <= 79*d+112 at htN
  change ts <= 10*d+12 at htS
  dsimp [ticks,clock]
  change tn+(ts+(9+1+0)) <= 89*d+134
  omega

end NLALocalIterationLowNumeratorPositiveExecution
end
