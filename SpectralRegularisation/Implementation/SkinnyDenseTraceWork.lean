module

public import SpectralRegularisation.Implementation.SkinnyDenseCallsWork
public import SpectralRegularisation.Implementation.SkinnyDenseGeometryWork

@[expose] public section

noncomputable section
namespace NLASkinnyDenseTrace
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLARectangularCropRoot NLASkinnyDenseProgram NLASkinnyDenseSetup NLASkinnyDenseCalls NLASkinnyDenseGeometry
open scoped ComplexConjugate

/-- All call-input promises are derived from the ordinary raw metadata and
executed assignments. The original matrices are read before any aliased final
output write. No transposed-array/product or execution witness is an input. -/
theorem skinnyDense_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n w a b output : ℕ) (s : MachineState) (h : Inputs n w a b output s) :
    ∃ ticks final, ChainExecution (sources scheme) s ticks final ∧ ticks ≤ rootClock q R n w ∧
      readRect final.memory output w n = readRect s.memory b w n*readRect s.memory a n n ∧
      Inputs n w a b output final ∧
      (∀ x, (x < output ∨ output+2*w*n ≤ x) →
        (x < freshBase n w a b output ∨ workspaceEnd q R n w a b output ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 1730 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨ready,hAllocation,hReady,hmReady,hrReady,hiReady⟩ := allocation_trace n w a b output s h
  have hLeftArgs : NLARectangularConjugateTranspose.Inputs n n a (freshBase n w a b output)
      (run leftArguments {ready with pc := 0}) := by
    constructor <;> simp [leftArguments,run,applyAssignment,value,destination,
      hReady.n_eq,hReady.left_eq,hReady.fresh_eq,hReady.zero]
  have hLeftArgsFrame (i : ℕ) (hi : 1700 ≤ i) :
      (run leftArguments {ready with pc := 0}).indices i = ready.indices i := by
    apply run_index_outside
    simp [leftArguments,destination]
    omega
  obtain ⟨ta,left,hLeft,htLeft,hLeftValue,hLeftCaches,hmLeft,hiLeft,hrLeft⟩ :=
    transpose_call leftArguments n n a (freshBase n w a b output) n w a b output ready hReady hLeftArgs hLeftArgsFrame
  rw [hmReady] at hLeftValue
  have hLeftLow (x : ℕ) (hx : x < freshBase n w a b output) : left.memory x = ready.memory x :=
    hmLeft x (Or.inl hx) (Or.inl (by unfold NLARectangularConjugateTranspose.freshBase;omega))
  have hBOriginal := readRect_low_frame ready.memory left.memory b w n (freshBase n w a b output)
    (fresh_covers n w a b output).2.1 hLeftLow
  rw [hmReady] at hBOriginal
  have hRightArgs : NLARectangularConjugateTranspose.Inputs w n b (rightBase n w a b output)
      (run rightArguments {left with pc := 0}) := by
    constructor <;> simp [rightArguments,run,applyAssignment,value,destination,
      hLeftCaches.n_eq,hLeftCaches.w_eq,hLeftCaches.right_eq,hLeftCaches.right_base,hLeftCaches.zero]
  have hRightArgsFrame (i : ℕ) (hi : 1700 ≤ i) :
      (run rightArguments {left with pc := 0}).indices i = left.indices i := by
    apply run_index_outside
    simp [rightArguments,destination]
    omega
  obtain ⟨tb,right,hRight,htRight,hRightValue,hRightCaches,hmRight,hiRight,hrRight⟩ :=
    transpose_call rightArguments w n b (rightBase n w a b output) n w a b output left
      hLeftCaches hRightArgs hRightArgsFrame
  rw [hBOriginal] at hRightValue
  have hRightLow (x : ℕ) (hx : x < rightBase n w a b output) : right.memory x = left.memory x :=
    hmRight x (Or.inl hx) (Or.inl (by unfold NLARectangularConjugateTranspose.freshBase;omega))
  have hAProtected := readRect_low_frame left.memory right.memory (freshBase n w a b output) n n
    (rightBase n w a b output) (by rfl) hRightLow
  rw [hLeftValue] at hAProtected
  obtain ⟨tm,product,hProduct,htProduct,hProductValue,hProductCaches,hmProduct,hiProduct,hrProduct⟩ :=
    product_call scheme hq n w a b output right hRightCaches
  rw [hAProtected,hRightValue] at hProductValue
  have hOutputArgs : NLARectangularConjugateTranspose.Inputs n w (productBase n w a b output) output
      (run outputArguments {product with pc := 0}) := by
    constructor <;> simp [outputArguments,run,applyAssignment,value,destination,
      hProductCaches.n_eq,hProductCaches.w_eq,hProductCaches.product_base,hProductCaches.output_eq,hProductCaches.zero]
  have hOutputArgsFrame (i : ℕ) (hi : 1700 ≤ i) :
      (run outputArguments {product with pc := 0}).indices i = product.indices i := by
    apply run_index_outside
    simp [outputArguments,destination]
    omega
  obtain ⟨tc,final,hOutput,htOutput,hOutputValue,hFinalCaches,hmOutput,hiOutput,hrOutput⟩ :=
    transpose_call outputArguments n w (productBase n w a b output) output n w a b output product
      hProductCaches hOutputArgs hOutputArgsFrame
  have hAll := NLAMatrixLinearForms.chainExecution_append
    (NLAMatrixLinearForms.chainExecution_append (NLAMatrixLinearForms.chainExecution_append
      (NLAMatrixLinearForms.chainExecution_append hAllocation hLeft) hRight) hProduct) hOutput
  refine ⟨(((14+ta)+tb)+tm)+tc,final,?_,?_,?_,hFinalCaches.toInputs,?_,?_,?_⟩
  · simpa only [sources,List.cons_append,List.nil_append] using hAll
  · have hSq := Nat.mul_self_le_mul_self (show n+n+1 ≤ 2*(n+w+1) by omega)
    change ta ≤ 80*(n+n+1)^2+4+2 at htLeft
    change tb ≤ 80*(w+n+1)^2+4+2 at htRight
    change tc ≤ 80*(n+w+1)^2+4+2 at htOutput
    unfold rootClock
    nlinarith only [htLeft,htRight,htProduct,htOutput,hSq]
  · rw [hOutputValue,hProductValue,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_conjTranspose]
  · intro x ho hw
    have hl := left_windows q R n w a b output x hw
    have hr := right_windows q R n w a b output x hw
    have hp := product_windows q R n w a b output x hw
    have hf := output_workspace_window q R n w a b output x hw
    have ho' : x < output ∨ output+2*n*w ≤ x := by simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using ho
    exact (hmOutput x ho' hf).trans ((hmProduct x hp.1 hp.2).trans
      ((hmRight x hr.1 hr.2).trans ((hmLeft x hl.1 hl.2).trans (congrFun hmReady x))))
  · intro i hi
    exact (hiOutput i hi).trans ((hiProduct i hi).trans ((hiRight i hi).trans
      ((hiLeft i hi).trans (hiReady i hi))))
  · intro i hi
    exact (hrOutput i hi).trans ((hrProduct i hi).trans ((hrRight i hi).trans
      ((hrLeft i hi).trans (congrFun hrReady i))))

end NLASkinnyDenseTrace
