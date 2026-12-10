module

public import SpectralRegularisation.Implementation.StructuredSchurUpdateProductsWork
public import SpectralRegularisation.Implementation.StructuredSchurUpdateGeometryWork

@[expose] public section

noncomputable section
namespace NLAStructuredSchurUpdatePrefix
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLARectangularCropRoot NLAStructuredSchurUpdateProgram NLAStructuredSchurUpdateSetup
open NLAStructuredSchurUpdateProducts NLAStructuredSchurUpdateGeometry
open NLASkinnyDenseSetup (readRect_low_frame)

def prefixSources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program := [
  program allocationArguments,
  program leftArguments,NLADenseSkinnyProgram.denseSkinnyProgram scheme,
  program lowerLeftArguments,NLADenseSkinnyProgram.denseSkinnyProgram scheme,
  program rightArguments,NLASkinnyDenseProgram.skinnyDenseProgram scheme,
  program upperRightArguments,NLASkinnyDenseProgram.skinnyDenseProgram scheme]

theorem prefix_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (d : Data) (s : MachineState) (h : Inputs d s) :
    ∃ ticks final, ChainExecution (prefixSources scheme) s ticks final ∧
      ticks ≤ 2*NLADenseSkinnyRoot.rootClock q R d.n d.w+2*NLASkinnyDenseProgram.rootClock q R d.n d.w+57 ∧
      readRect final.memory (freshBase d) d.n d.w = readRect s.memory d.k d.n d.n*readRect s.memory d.u1 d.n d.w ∧
      readRect final.memory (tempCL d) d.n d.w = readRect s.memory d.c d.n d.n*readRect s.memory d.k d.n d.n*readRect s.memory d.u1 d.n d.w ∧
      readRect final.memory (tempR d) d.w d.n = readRect s.memory d.v1 d.w d.n*readRect s.memory d.k d.n d.n ∧
      readRect final.memory (tempRB d) d.w d.n = readRect s.memory d.v1 d.w d.n*readRect s.memory d.k d.n d.n*readRect s.memory d.b d.n d.n ∧
      Caches d final ∧
      (∀ x, x < freshBase d ∨ workspaceEnd q R d ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 1900 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨ready,hReadyTrace,hReady,hmReady,hrReady,hiReady⟩ := allocation_trace d s h
  have hLArgs : NLADenseSkinnySetup.RawInputs d.n d.w d.k d.u1 (freshBase d)
      (run leftArguments {ready with pc := 0}) := by
    constructor <;> simp [leftArguments,run,applyAssignment,value,destination,hReady.n_eq,hReady.w_eq,hReady.k_eq,hReady.u1_eq,hReady.fresh_eq,hReady.zero]
  have hLFrame (i : ℕ) (hi : 1850 ≤ i) : (run leftArguments {ready with pc := 0}).indices i = ready.indices i := by
    apply run_index_outside
    simp [leftArguments,destination]
    omega
  obtain ⟨tl,left,heL,htL,hLValue,hLeft,hmL,hiL,hrL⟩ := dense_call scheme hq leftArguments d.k d.u1 (freshBase d) d ready hReady hLArgs hLFrame
  rw [hmReady] at hLValue
  have hLowL (x : ℕ) (hx : x < freshBase d) : left.memory x = s.memory x := by
    have hCover := (NLADenseSkinnyGeometry.fresh_covers d.n d.w d.k d.u1 (freshBase d)).2.2
    exact (hmL x (Or.inl hx) (Or.inl (by omega))).trans (congrFun hmReady x)
  have hC := readRect_low_frame s.memory left.memory d.c d.n d.n (freshBase d) (square_sources_before_fresh d).2.2 hLowL
  have hCLArgs : NLADenseSkinnySetup.RawInputs d.n d.w d.c (freshBase d) (tempCL d)
      (run lowerLeftArguments {left with pc := 0}) := by
    constructor <;> simp [lowerLeftArguments,run,applyAssignment,value,destination,hLeft.n_eq,hLeft.w_eq,hLeft.c_eq,hLeft.fresh_eq,hLeft.cl_eq,hLeft.zero]
  have hCLFrame (i : ℕ) (hi : 1850 ≤ i) : (run lowerLeftArguments {left with pc := 0}).indices i = left.indices i := by
    apply run_index_outside
    simp [lowerLeftArguments,destination]
    omega
  obtain ⟨tcl,cl,heCL,htCL,hCLValue,hCL,hmCL,hiCL,hrCL⟩ := dense_call scheme hq lowerLeftArguments d.c (freshBase d) (tempCL d) d left hLeft hCLArgs hCLFrame
  rw [hC,hLValue] at hCLValue
  have hLowCL (x : ℕ) (hx : x < tempCL d) : cl.memory x = left.memory x := by
    have hCover := (NLADenseSkinnyGeometry.fresh_covers d.n d.w d.c (freshBase d) (tempCL d)).2.2
    exact hmCL x (Or.inl hx) (Or.inl (by omega))
  have hLowCLOriginal (x : ℕ) (hx : x < freshBase d) : cl.memory x = s.memory x :=
    (hLowCL x (by have hb := (temp_bounds d).1;omega)).trans (hLowL x hx)
  have hK := readRect_low_frame s.memory cl.memory d.k d.n d.n (freshBase d) (square_sources_before_fresh d).1 hLowCLOriginal
  have hV1 := readRect_low_frame s.memory cl.memory d.v1 d.w d.n (freshBase d)
    (by simpa only [words,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using (thin_sources_before_fresh d).2.2.1) hLowCLOriginal
  have hRArgs : NLASkinnyDenseProgram.Inputs d.n d.w d.k d.v1 (tempR d)
      (run rightArguments {cl with pc := 0}) := by
    constructor <;> simp [rightArguments,run,applyAssignment,value,destination,hCL.n_eq,hCL.w_eq,hCL.k_eq,hCL.v1_eq,hCL.r_eq,hCL.zero]
  have hRFrame (i : ℕ) (hi : 1850 ≤ i) : (run rightArguments {cl with pc := 0}).indices i = cl.indices i := by
    apply run_index_outside
    simp [rightArguments,destination]
    omega
  obtain ⟨tr,right,heR,htR,hRValue,hRight,hmR,hiR,hrR⟩ := skinny_call scheme hq rightArguments d.k d.v1 (tempR d) d cl hCL hRArgs hRFrame
  rw [hV1,hK] at hRValue
  have hLowR (x : ℕ) (hx : x < tempR d) : right.memory x = cl.memory x := by
    have hCover := (NLASkinnyDenseSetup.fresh_covers d.n d.w d.k d.v1 (tempR d)).2.2
    exact hmR x (Or.inl hx) (Or.inl (by omega))
  have hLowROriginal (x : ℕ) (hx : x < freshBase d) : right.memory x = s.memory x :=
    (hLowR x (by have hb := (temp_bounds d).1.trans (temp_bounds d).2.1;omega)).trans (hLowCLOriginal x hx)
  have hB := readRect_low_frame s.memory right.memory d.b d.n d.n (freshBase d) (square_sources_before_fresh d).2.1 hLowROriginal
  have hRBArgs : NLASkinnyDenseProgram.Inputs d.n d.w d.b (tempR d) (tempRB d)
      (run upperRightArguments {right with pc := 0}) := by
    constructor <;> simp [upperRightArguments,run,applyAssignment,value,destination,hRight.n_eq,hRight.w_eq,hRight.b_eq,hRight.r_eq,hRight.rb_eq,hRight.zero]
  have hRBFrame (i : ℕ) (hi : 1850 ≤ i) : (run upperRightArguments {right with pc := 0}).indices i = right.indices i := by
    apply run_index_outside
    simp [upperRightArguments,destination]
    omega
  obtain ⟨trb,final,heRB,htRB,hRBValue,hFinal,hmRB,hiRB,hrRB⟩ := skinny_call scheme hq upperRightArguments d.b (tempR d) (tempRB d) d right hRight hRBArgs hRBFrame
  rw [hRValue,hB] at hRBValue
  have hLowRB (x : ℕ) (hx : x < tempRB d) : final.memory x = right.memory x := by
    have hCover := (NLASkinnyDenseSetup.fresh_covers d.n d.w d.b (tempR d) (tempRB d)).2.2
    exact hmRB x (Or.inl hx) (Or.inl (by omega))
  have hLCL := readRect_low_frame left.memory cl.memory (freshBase d) d.n d.w (tempCL d) (by rfl) hLowCL
  have hLR := readRect_low_frame cl.memory right.memory (freshBase d) d.n d.w (tempR d)
    (by unfold tempR tempCL words;omega) hLowR
  have hLFinal := readRect_low_frame right.memory final.memory (freshBase d) d.n d.w (tempRB d)
    (by unfold tempRB tempR tempCL words;omega) hLowRB
  rw [hLR,hLCL,hLValue] at hLFinal
  have hCLR := readRect_low_frame cl.memory right.memory (tempCL d) d.n d.w (tempR d) (by rfl) hLowR
  have hCLFinal := readRect_low_frame right.memory final.memory (tempCL d) d.n d.w (tempRB d)
    (by unfold tempRB tempR words;omega) hLowRB
  rw [hCLR,hCLValue] at hCLFinal
  have hRFinal := readRect_low_frame right.memory final.memory (tempR d) d.w d.n (tempRB d)
    (by simp [tempRB,words,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]) hLowRB
  rw [hRValue] at hRFinal
  have hAll := NLAMatrixLinearForms.chainExecution_append
    (NLAMatrixLinearForms.chainExecution_append (NLAMatrixLinearForms.chainExecution_append
      (NLAMatrixLinearForms.chainExecution_append hReadyTrace heL) heCL) heR) heRB
  refine ⟨(((29+tl)+tcl)+tr)+trb,final,?_,?_,hLFinal,?_,hRFinal,?_,hFinal,?_,?_,?_⟩
  · simpa only [prefixSources,List.cons_append,List.nil_append] using hAll
  · change tl ≤ NLADenseSkinnyRoot.rootClock q R d.n d.w+5+2 at htL
    change tcl ≤ NLADenseSkinnyRoot.rootClock q R d.n d.w+5+2 at htCL
    change tr ≤ NLASkinnyDenseProgram.rootClock q R d.n d.w+5+2 at htR
    change trb ≤ NLASkinnyDenseProgram.rootClock q R d.n d.w+5+2 at htRB
    omega
  · simpa only [Matrix.mul_assoc] using hCLFinal
  · exact hRBValue
  · intro x hx
    have h1 := left_windows q R d x hx
    have h2 := lower_left_windows q R d x hx
    have h3 := right_windows q R d x hx
    have h4 := upper_right_windows q R d x hx
    exact (hmRB x h4.1 h4.2).trans ((hmR x h3.1 h3.2).trans
      ((hmCL x h2.1 h2.2).trans ((hmL x h1.1 h1.2).trans (congrFun hmReady x))))
  · intro i hi;exact (hiRB i (by omega)).trans ((hiR i (by omega)).trans
      ((hiCL i (by omega)).trans ((hiL i (by omega)).trans (hiReady i hi))))
  · intro i hi;exact (hrRB i hi).trans ((hrR i hi).trans
      ((hrCL i hi).trans ((hrL i hi).trans (congrFun hrReady i))))

end NLAStructuredSchurUpdatePrefix

