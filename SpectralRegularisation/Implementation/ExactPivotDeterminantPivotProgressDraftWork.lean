module

public import SpectralRegularisation.Implementation.ExactPivotDeterminantPivotStageDraftWork
public import SpectralRegularisation.Implementation.ExactPivotDeterminantStageClockDraftWork

@[expose] public section

/-! Transport of the mathematical outer invariant through the actual found-pivot stage.
Execution is supplied only locally by its preceding checked stage, not as an ordinary
determinant input. -/
noncomputable section
set_option autoImplicit false
namespace NLAExactPivotDeterminantDraft
open DeterministicSpectralRegularisation NLAPolynomialDegree
open scoped BigOperators

theorem leadingProduct_rows (k arena j : ℕ) (hjk : j≤k) (memory original : ℕ→ℝ)
    (hRows : ∀ row : Fin k,row.val < j → sourceMatrix k arena memory row=sourceMatrix k arena original row) :
    leadingProduct k arena j memory=leadingProduct k arena j original := by
  apply Finset.prod_congr rfl
  intro i hi
  have hij : i<j := Finset.mem_range.mp hi
  let row : Fin k:=⟨i,by omega⟩
  exact congrFun (hRows row hij) row

theorem leadingProduct_succ (k arena j : ℕ) (memory : ℕ→ℝ) :
    leadingProduct k arena (j+1) memory=
      leadingProduct k arena j memory*readComplex memory arena (j*k+j) := by
  exact Finset.prod_range_succ (fun i=>readComplex memory arena (i*k+i)) j

theorem pivot_invariant_after_stage (k source arena : ℕ) (j : Fin k)
    (epsilon sigma : ℂ) (initial current final : MachineState) (ticks : ℕ)
    (h : PivotInvariant k source arena j.val epsilon initial current)
    (hRun : execute determinantProgram ticks current=some final)
    (hPc : final.pc=23) (hCache : Cached k source arena final)
    (hCounter : final.indices 42620=j.val+1) (hSign : sigma=1 ∨ sigma=-1)
    (hDet : (sourceMatrix k arena current.memory).det=sigma*(sourceMatrix k arena final.memory).det)
    (hAcc : (⟨final.registers 2,final.registers 3⟩:ℂ)=
      sigma*(⟨current.registers 2,current.registers 3⟩:ℂ)*sourceMatrix k arena final.memory j j)
    (hUpper : PartialUpper (j.val+1) (sourceMatrix k arena final.memory))
    (hPivot : sourceMatrix k arena final.memory j j ≠ 0)
    (hPrevious : ∀ row : Fin k,row.val < j.val →
      sourceMatrix k arena final.memory row=sourceMatrix k arena current.memory row)
    (hMemory : ∀ address,address < arena ∨ arena+2*k*k ≤ address →
      final.memory address=current.memory address) :
    PivotInvariant k source arena (j.val+1) (epsilon*sigma) initial final := by
  have hPrefix:=leadingProduct_rows k arena j.val (by omega) final.memory current.memory hPrevious
  refine ⟨hPc,hCache,hCounter,by omega,?_,?_,?_,hUpper,?_,?_,?_,?_⟩
  · rcases h.sign with hE|hE <;> rcases hSign with hS|hS <;> simp [hE,hS]
  · rw [h.determinant,hDet]
    ring
  · rw [hAcc,h.accumulator,leadingProduct_succ,hPrefix]
    change sigma*(epsilon*leadingProduct k arena j.val current.memory)*
      readComplex final.memory arena (j.val*k+j.val)=
        (epsilon*sigma)*(leadingProduct k arena j.val current.memory*
          readComplex final.memory arena (j.val*k+j.val))
    ring
  · intro i hi
    by_cases hOld : i<j.val
    · let row : Fin k:=⟨i,by omega⟩
      have he:=congrFun (hPrevious row hOld) row
      change sourceMatrix k arena final.memory row row≠0
      rw [he]
      exact h.pivots i hOld
    · have heq : i=j.val := by omega
      simpa only [sourceMatrix,heq] using hPivot
  · intro address ha
    exact (hMemory address ha).trans (h.memory address ha)
  · intro r hr
    exact ((determinant_high_frames current final ticks hRun).1 r hr).trans (h.indices r hr)
  · intro r hr
    exact ((determinant_high_frames current final ticks hRun).2 r hr).trans (h.registers r hr)

end NLAExactPivotDeterminantDraft
