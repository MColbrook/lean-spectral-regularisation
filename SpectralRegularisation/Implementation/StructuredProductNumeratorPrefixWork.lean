module

public import SpectralRegularisation.Implementation.StructuredProductNumeratorSetupWork
public import SpectralRegularisation.Implementation.StructuredProductKernelCallsWork

@[expose] public section

noncomputable section
namespace NLAStructuredProductNumeratorPrefix
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLARectangularCropRoot NLAStructuredProductNumeratorProgram NLAStructuredProductNumeratorSetup
open NLASkinnyDenseSetup (readRect_low_frame)

def prefixSources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program := [
  program allocationArguments,program rightArguments,NLASkinnyDenseProgram.skinnyDenseProgram scheme,
  program leftArguments,NLADenseSkinnyProgram.denseSkinnyProgram scheme]

def prefixEnd (q R : ℕ) (d : Data) : ℕ := max (firstBase d)
  (max (NLASkinnyDenseProgram.workspaceEnd q R d.n d.w d.b d.va (freshBase d))
    (NLADenseSkinnyGridInvariant.workspaceEnd q R d.n d.w d.a d.ub (aubBase d)))

theorem prefix_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (d : Data) (s : MachineState) (h : Inputs d s) :
    ∃ ticks final, ChainExecution (prefixSources scheme) s ticks final ∧
      ticks ≤ NLASkinnyDenseProgram.rootClock q R d.n d.w+NLADenseSkinnyRoot.rootClock q R d.n d.w+
        allocationArguments.length+15 ∧
      readRect final.memory (freshBase d) d.w d.n = readRect s.memory d.va d.w d.n*readRect s.memory d.b d.n d.n ∧
      readRect final.memory (aubBase d) d.n d.w = readRect s.memory d.a d.n d.n*readRect s.memory d.ub d.n d.w ∧
      Caches d final ∧
      (∀ x, x < freshBase d ∨ prefixEnd q R d ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 3100 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨allocated,hAllocation,hCache,hmA,hrA,hiA⟩ := allocation_trace d s h
  have hRight : NLASkinnyDenseProgram.Inputs d.n d.w d.b d.va (freshBase d)
      (run rightArguments {allocated with pc := 0}) := by
    constructor <;> simp [rightArguments,run,applyAssignment,value,destination,hCache.n_eq,hCache.w_eq,
      hCache.b_eq,hCache.va_eq,hCache.fresh_eq,hCache.zero]
  have hRightFrame (i : ℕ) (hi : 3000 ≤ i) :
      (run rightArguments {allocated with pc := 0}).indices i = allocated.indices i := by
    apply run_index_outside
    simp [rightArguments,destination]
    omega
  obtain ⟨tr,right,heR,htR,hR,hmR,hiR,hrR⟩ :=
    NLAStructuredProductKernelCalls.skinny_call scheme hq rightArguments d.n d.w d.b d.va
      (freshBase d) allocated hRight hRightFrame
  rw [hmA] at hR hmR
  have hRC : Caches d right := Caches.transfer d hCache (by intro i hlo hhi;exact hiR i hlo)
  have hRightFresh : freshBase d ≤ NLASkinnyDenseProgram.freshBase d.n d.w d.b d.va (freshBase d) := by
    unfold NLASkinnyDenseProgram.freshBase
    omega
  have hLowR (x : ℕ) (hx : x < freshBase d) : right.memory x = s.memory x :=
    hmR x (Or.inl hx) (Or.inl (hx.trans_le hRightFresh))
  have hAValue := readRect_low_frame s.memory right.memory d.a d.n d.n (freshBase d)
    (by simpa only [squareWords] using (original_ends_before_fresh d).1) hLowR
  have hUBValue := readRect_low_frame s.memory right.memory d.ub d.n d.w (freshBase d)
    (by simpa only [thinWords] using (original_ends_before_fresh d).2.2.2.2.1) hLowR
  have hLeft : NLADenseSkinnySetup.RawInputs d.n d.w d.a d.ub (aubBase d)
      (run leftArguments {right with pc := 0}) := by
    constructor <;> simp [leftArguments,run,applyAssignment,value,destination,hRC.n_eq,hRC.w_eq,
      hRC.a_eq,hRC.ub_eq,hRC.aub_eq,hRC.zero]
  have hLeftFrame (i : ℕ) (hi : 3000 ≤ i) :
      (run leftArguments {right with pc := 0}).indices i = right.indices i := by
    apply run_index_outside
    simp [leftArguments,destination]
    omega
  obtain ⟨tl,final,heL,htL,hL,hmL,hiL,hrL⟩ :=
    NLAStructuredProductKernelCalls.dense_call scheme hq leftArguments d.n d.w d.a d.ub
      (aubBase d) right hLeft hLeftFrame
  rw [hAValue,hUBValue] at hL
  have hLeftFresh : aubBase d ≤ NLADenseSkinnySetup.freshBase d.n d.w d.a d.ub (aubBase d) := by
    exact (Nat.le_add_right _ _).trans (le_max_right _ _)
  have hLowL (x : ℕ) (hx : x < aubBase d) : final.memory x = right.memory x :=
    hmL x (Or.inl hx) (Or.inl (hx.trans_le hLeftFresh))
  have hRFinal := readRect_low_frame right.memory final.memory (freshBase d) d.w d.n (aubBase d)
    (by simp [aubBase,thinWords,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]) hLowL
  rw [hR] at hRFinal
  have hAll := NLAMatrixLinearForms.chainExecution_append
    (NLAMatrixLinearForms.chainExecution_append hAllocation heR) heL
  refine ⟨allocationArguments.length+1+tr+tl,final,?_,?_,hRFinal,hL,
    Caches.transfer d hRC (by intro i hlo hhi;exact hiL i hlo),?_,?_,?_⟩
  · simpa only [prefixSources,List.cons_append,List.nil_append] using hAll
  · change tr ≤ NLASkinnyDenseProgram.rootClock q R d.n d.w+5+2 at htR
    change tl ≤ NLADenseSkinnyRoot.rootClock q R d.n d.w+5+2 at htL
    omega
  · intro x hx
    rcases hx with hx|hx
    · have hOrder := (temporary_order d).1
      exact (hLowL x (hx.trans_le hOrder)).trans (hLowR x hx)
    · have hF : firstBase d ≤ x := (le_max_left _ _).trans hx
      have hER : NLASkinnyDenseProgram.workspaceEnd q R d.n d.w d.b d.va (freshBase d) ≤ x :=
        (le_max_left _ _).trans ((le_max_right _ _).trans hx)
      have hEL : NLADenseSkinnyGridInvariant.workspaceEnd q R d.n d.w d.a d.ub (aubBase d) ≤ x :=
        (le_max_right _ _).trans ((le_max_right _ _).trans hx)
      have hAfterL : aubBase d+2*d.n*d.w ≤ x := by simpa only [firstBase,thinWords] using hF
      have hAfterR : freshBase d+2*d.w*d.n ≤ x := by
        have hOrder := (temporary_order d).2.1
        simp only [aubBase,thinWords] at hOrder
        nlinarith only [hF,hOrder]
      exact (hmL x (Or.inr hAfterL) (Or.inr hEL)).trans (hmR x (Or.inr hAfterR) (Or.inr hER))
  · intro i hi
    exact (hiL i (by omega)).trans ((hiR i (by omega)).trans (hiA i hi))
  · intro i hi
    exact (hrL i hi).trans ((hrR i hi).trans (congrFun hrA i))

end NLAStructuredProductNumeratorPrefix
