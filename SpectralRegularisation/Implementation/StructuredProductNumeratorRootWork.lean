module

public import SpectralRegularisation.Implementation.StructuredProductNumeratorPrefixWork
public import SpectralRegularisation.Implementation.StructuredProductNumeratorTailWork

@[expose] public section

noncomputable section
namespace NLAStructuredProductNumeratorRoot
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLARectangularCropRoot NLAStructuredProductNumeratorProgram NLAStructuredProductNumeratorSetup
  NLAStructuredProductNumeratorPrefix NLAStructuredProductNumeratorTail
open NLASkinnyDenseSetup (readRect_low_frame)

def workspaceEnd (q R : ℕ) (d : Data) : ℕ := max (prefixEnd q R d) (tailEnd q R d)

theorem numerator_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (d : Data) (s : MachineState) (h : Inputs d s) :
    ∃ ticks final, ChainExecution (sources scheme) s ticks final ∧ ticks ≤ numeratorClock q R d ∧
      readRect final.memory d.output d.n d.n =
        readRect s.memory d.ua d.n d.w*(readRect s.memory d.va d.w d.n*readRect s.memory d.b d.n d.n)+
          (readRect s.memory d.a d.n d.n*readRect s.memory d.ub d.n d.w)*readRect s.memory d.vb d.w d.n ∧
      Caches d final ∧
      (∀ x, (x < d.output ∨ d.output+squareWords d ≤ x) →
        (x < freshBase d ∨ workspaceEnd q R d ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 3100 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨tp,computed,hPrefix,htP,hR,hL,hCache,hmP,hiP,hrP⟩ := prefix_trace scheme hq d s h
  have hLow (x : ℕ) (hx : x < freshBase d) : computed.memory x = s.memory x := hmP x (Or.inl hx)
  have hUA := readRect_low_frame s.memory computed.memory d.ua d.n d.w (freshBase d)
    (by simpa only [thinWords] using (original_ends_before_fresh d).2.2.1) hLow
  have hVB := readRect_low_frame s.memory computed.memory d.vb d.w d.n (freshBase d)
    (by simpa only [thinWords,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using
      (original_ends_before_fresh d).2.2.2.2.2.1) hLow
  obtain ⟨tt,final,hTail,htT,hValue,hFinal,hmT,hiT,hrT⟩ := tail_trace scheme hq d computed hCache
  rw [hUA,hVB,hR,hL] at hValue
  have hAll := NLAMatrixLinearForms.chainExecution_append hPrefix hTail
  refine ⟨tp+tt,final,?_,?_,hValue,hFinal,?_,?_,?_⟩
  · simpa only [sources,prefixSources,tailSources,List.cons_append,List.nil_append] using hAll
  · unfold numeratorClock
    omega
  · intro x ho hw
    have hP : x < freshBase d ∨ prefixEnd q R d ≤ x := by
      rcases hw with hx|hx
      · exact Or.inl hx
      · exact Or.inr ((le_max_left _ _).trans hx)
    have hT : x < freshBase d ∨ tailEnd q R d ≤ x := by
      rcases hw with hx|hx
      · exact Or.inl hx
      · exact Or.inr ((le_max_right _ _).trans hx)
    exact (hmT x ho hT).trans (hmP x hP)
  · intro i hi;exact (hiT i (by omega)).trans (hiP i hi)
  · intro i hi;exact (hrT i hi).trans (hrP i hi)

theorem numeratorProgram_length {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) :
    (numeratorProgram scheme).length = programSize (sources scheme)+1 := by
  simp [numeratorProgram,chainCode_length,programSize]

/-- ONE fixed program computes the actual product-displacement numerator.
All input/output aliases, zero orders/widths and arbitrary scratch are included.
Matrix values, products and execution traces are not runtime input oracles. -/
theorem numeratorProgram_correct {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (d : Data) (s : MachineState) (hp : s.pc = 0) (h : Inputs d s) :
    ∃ ticks final, execute (numeratorProgram scheme) ticks s = some final ∧ Halted (numeratorProgram scheme) final ∧
      final.pc = programSize (sources scheme) ∧ ticks ≤ numeratorClock q R d ∧
      readRect final.memory d.output d.n d.n =
        readRect s.memory d.ua d.n d.w*(readRect s.memory d.va d.w d.n*readRect s.memory d.b d.n d.n)+
          (readRect s.memory d.a d.n d.n*readRect s.memory d.ub d.n d.w)*readRect s.memory d.vb d.w d.n ∧
      Caches d final ∧
      (∀ x, (x < d.output ∨ d.output+squareWords d ≤ x) →
        (x < freshBase d ∨ workspaceEnd q R d ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 3100 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨t,result,hTrace,ht,hValue,hCache,hm,hi,hr⟩ := numerator_trace scheme hq d s h
  have hNonempty : sources scheme ≠ [] := by simp [sources]
  have he := chainExecution_compile hTrace [] [.halt] (programSize (sources scheme))
  simp only [List.nil_append,List.length_nil,ite_eq_right hNonempty] at he
  have hStart : {s with pc := 0} = s := by rw [←hp]
  rw [hStart] at he
  let final : MachineState := {result with pc := programSize (sources scheme)}
  refine ⟨t,final,he,?_,rfl,ht,hValue,Caches.transfer d hCache (by intro i hlo hhi;rfl),hm,hi,hr⟩
  change (numeratorProgram scheme)[programSize (sources scheme)]? = some .halt
  rw [numeratorProgram,List.getElem?_append_right (by simp [chainCode_length,programSize])]
  simp [chainCode_length,programSize]

end NLAStructuredProductNumeratorRoot
