module

public import SpectralRegularisation.Implementation.RootStoredRowDivisionSetupWork

@[expose] public section

/-! One executed rectangular row division. The scalar division guard is
proved from the actual positive factor word before invoking the attributed
raw-vector kernel. The output row and every frame are actual postconditions. -/
noncomputable section
set_option autoImplicit false
namespace NLARootStoredRowDivision
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLAPolynomialDegree

theorem row_correct (rows cols source factors row : ℕ) (initial : MachineState)
    (hp : initial.pc=0) (h : Cache rows cols source factors row initial)
    (hPositive : 0 < initial.memory (factors+2*row)) :
    ∃ ticks final,execute rowProgram ticks initial=some final ∧ Halted rowProgram final ∧
      ticks ≤ 18*cols+17 ∧ RowResult cols source factors row initial final := by
  have h0 : Cache rows cols source factors row {initial with pc:=0} := by exact {h with}
  let a:=ready cols source factors row {initial with pc:=0}
  obtain ⟨heA,hhA⟩:=setup_correct {initial with pc:=0} rfl h0
  obtain ⟨hBase,hCount,hScalar⟩:=ready_values cols source factors row {initial with pc:=0}
  let scalar : ℝ:=initial.memory (factors+2*row)
  have hNonzero : (scalar:ℂ)≠0 := by exact_mod_cast (ne_of_gt hPositive)
  obtain ⟨done,heD,hhD,_,hD⟩:=NLAVectorRawScale.scaleProgram_correct cols (source+2*(row*cols))
    (scalar:ℂ) {a with pc:=0} rfl hBase hCount hScalar (Or.inr hNonzero)
  let ticks:=8+1+(18*cols+7+1+0)
  have hTrace : ChainExecution rowSources initial ticks done :=
    .cons _ _ initial a done 8 _ heA hhA
      (.cons _ [] a done done (18*cols+7) 0 heD hhD (.nil done))
  have he:=NLARootChargedChainEndpoint.chain_executes rowSources rowSize
    (by simp [rowSources]) initial done ticks hp hTrace
  let final : MachineState:={done with pc:=rowSize}
  refine ⟨ticks,final,he,row_halted final rfl,by dsimp [ticks];omega,?_,?_,?_,?_,?_⟩
  · intro j
    have hw:=hD.words j.val j.isLt
    change NLAPolynomialDegree.readComplex done.memory (source+2*(row*cols)) j.val=
      NLAPolynomialDegree.readComplex initial.memory (source+2*(row*cols)) j.val/(scalar:ℂ) at hw
    simpa only [row_slot] using hw
  · intro x hx
    exact hD.memory x hx
  · intro i hi
    exact (hD.indices i (by unfold Protected at hi;omega)).trans
      (ready_protected cols source factors row {initial with pc:=0} i hi)
  · intro i hi
    exact (hD.indices i (by unfold Outside at hi;omega)).trans
      (ready_outside cols source factors row {initial with pc:=0} i hi)
  · intro i hi
    exact (hD.registers i (by omega)).trans
      (ready_reals cols source factors row {initial with pc:=0} i hi)

end NLARootStoredRowDivision
end
