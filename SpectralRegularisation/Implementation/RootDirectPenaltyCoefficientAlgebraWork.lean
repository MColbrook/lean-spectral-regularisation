module

public import SpectralRegularisation.Implementation.RootDirectPenaltyCoefficientStateWork
public import SpectralRegularisation.Implementation.RootLocalStagePotentialAlgebraWork

@[expose] public section

/-! Reuses the checked trace_cross entry-sum identity with attribution.
Only the true coefficient of the actual supplied matrix and ordinary row
is identified; no norm or desired phase choice is assumed. -/
noncomputable section
set_option autoImplicit false
namespace NLARootDirectPenaltyCoefficient
open DeterministicSpectralRegularisation NLAPolynomialDegree Matrix
open scoped BigOperators

theorem trace_words (s : MachineState) :
    Matrix.trace ((matrix s)ᴴ*direction s)=
      ∑ i : Fin (order s),∑ j : Fin (order s),
        star (readComplex s.memory (s.indices 118000) (i.val*order s+j.val))*
          readComplex s.memory (s.indices 118001) i.val*
          readComplex s.memory (s.indices 118002) j.val := by
  rw [NLARootLocalStagePotential.trace_cross]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [matrix,NLAMatrixMemoryRefinement.readMatrix,NLAMatrixBlockGather.complexWord,
    direction,NLARootLocalStagePotential.rowOuter,column,ordinaryRow,readComplex]
  simp only [Nat.mul_comm]
  ring

theorem outerSum_trace (s : MachineState) : outerSum s (order s)=
    Matrix.trace ((matrix s)ᴴ*direction s) := by
  rw [trace_words]
  change (∑ a∈Finset.range (order s),readComplex s.memory (s.indices 118001) a*innerSum s a (order s))=_
  rw [←Fin.sum_univ_eq_sum_range (fun a=>readComplex s.memory (s.indices 118001) a*
    innerSum s a (order s)) (order s)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [innerSum,Finset.mul_sum]
  rw [←Fin.sum_univ_eq_sum_range (fun j=>readComplex s.memory (s.indices 118001) i.val*
    rowTerm s i.val j) (order s)]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [rowTerm]
  ring

theorem raw_clock_bound (n : ℕ) : ticks n ≤ 64*(n+1)^2 := by
  dsimp only [ticks]
  nlinarith only [Nat.zero_le n,Nat.zero_le (n*n)]

theorem result_source_words {initial final : MachineState} (h : Result initial final) :
    order final=order initial ∧ level final=level initial ∧
      delta final=delta initial ∧ radius final=radius initial ∧
      final.indices 31=initial.indices 31 ∧
      final.indices 118000=initial.indices 118000 ∧
      final.indices 118001=initial.indices 118001 ∧
      final.indices 118002=initial.indices 118002 ∧
      final.memory=initial.memory := by
  exact ⟨h.indices 0 (by decide),h.indices 91010 (by decide),
    h.registers 90000 (by decide),h.registers 106180 (by decide),
    h.indices 31 (by decide),h.indices 118000 (by decide),h.indices 118001 (by decide),
    h.indices 118002 (by decide),h.memory⟩

theorem result_paper_coefficient {initial final : MachineState} (h : Result initial final)
    (p : NLARootLocalStagePotential.Parameters)
    (hn : initial.indices 0=p.n) (hL : initial.indices 91010=p.L)
    (hd : initial.registers 90000=p.delta) (hr : initial.registers 106180=p.radius) :
    output final=NLARootLocalStagePotential.coefficient p
      (NLAMatrixMemoryRefinement.readMatrix initial.memory (initial.indices 118000) p.n)
      (NLARootLocalStagePotential.rowOuter
        (fun i : Fin p.n=>readComplex initial.memory (initial.indices 118001) i.val)
        (fun j : Fin p.n=>readComplex initial.memory (initial.indices 118002) j.val)) := by
  have hv:=h.value
  unfold coefficient nu matrix direction column ordinaryRow order level delta radius at hv
  have hTrace:=congrArg (fun n : ℕ=>Matrix.trace
    ((NLAMatrixMemoryRefinement.readMatrix initial.memory (initial.indices 118000) n)ᴴ*
      NLARootLocalStagePotential.rowOuter
        (fun i : Fin n=>readComplex initial.memory (initial.indices 118001) i.val)
        (fun j : Fin n=>readComplex initial.memory (initial.indices 118002) j.val))) hn
  rw [hTrace] at hv
  simpa only [NLARootLocalStagePotential.coefficient,NLARootLocalStagePotential.nu,
    hn,hL,hd,hr] using hv

end NLARootDirectPenaltyCoefficient
end
