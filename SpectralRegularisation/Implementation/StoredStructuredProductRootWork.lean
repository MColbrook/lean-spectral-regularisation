module

public import SpectralRegularisation.Implementation.StoredStructuredProductPrefixWork
public import SpectralRegularisation.Implementation.StoredStructuredProductCompletionCallWork

@[expose] public section

noncomputable section
namespace NLAStoredStructuredProductRoot
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLARectangularCropRoot NLAStoredStructuredProductProgram NLAStoredStructuredProductSetup
  NLAStoredStructuredProductNumeratorCall NLAStoredStructuredProductPrefix NLAStoredStructuredProductCompletionCall

def numeratorMatrix (d : Data) (memory : ℕ → ℝ) : Matrix (Fin d.n) (Fin d.n) ℂ :=
  readRect memory d.ua d.n d.w*(readRect memory d.va d.w d.n*readRect memory d.b d.n d.n)+
    (readRect memory d.a d.n d.n*readRect memory d.ub d.n d.w)*readRect memory d.vb d.w d.n

def productTarget (d : Data) (memory : ℕ → ℝ) : Matrix (Fin d.n) (Fin d.n) ℂ := fun i j =>
  if NLANodewiseQuotient.complexWord memory (d.nodeA+2*i.val) =
      NLANodewiseQuotient.complexWord memory (d.nodeC+2*j.val)
  then (readRect memory d.a d.n d.n*readRect memory d.b d.n d.n) i i
  else numeratorMatrix d memory i j/
    (NLANodewiseQuotient.complexWord memory (d.nodeA+2*i.val)-
      NLANodewiseQuotient.complexWord memory (d.nodeC+2*j.val))

theorem nodeWord_low_frame (n base stop : ℕ) (original final : ℕ → ℝ)
    (hEnd : base+2*n ≤ stop) (hFrame : ∀ x, x < stop → final x = original x) (i : Fin n) :
    NLANodewiseQuotient.complexWord final (base+2*i.val) =
      NLANodewiseQuotient.complexWord original (base+2*i.val) := by
  apply Complex.ext <;> simp only [NLANodewiseQuotient.complexWord]
  · exact hFrame _ (by omega)
  · exact hFrame _ (by omega)

theorem product_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (d : Data) (s : MachineState) (h : Inputs d s) (hSeparated : OutputSeparated d) :
    ∃ ticks final, ChainExecution (sources scheme) s ticks final ∧ ticks ≤ productClock q R d ∧
      readRect final.memory d.output d.n d.n = productTarget d s.memory ∧ Caches d final ∧
      (∀ x, (x < d.output ∨ d.output+squareWords d ≤ x) →
        (x < freshBase d ∨ workspaceEnd q R d ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 3600 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨tp,computed,hPrefix,htP,hN,hD,hCache,hmP,hiP,hrP⟩ := prefix_trace scheme hq d s h
  have hLow (x : ℕ) (hx : x < freshBase d) : computed.memory x = s.memory x := hmP x (Or.inl hx)
  have hNodeA (i : Fin d.n) := nodeWord_low_frame d.n d.nodeA (freshBase d) s.memory computed.memory
    (by unfold freshBase;omega) hLow i
  have hNodeC (j : Fin d.n) := nodeWord_low_frame d.n d.nodeC (freshBase d) s.memory computed.memory
    (by unfold freshBase;omega) hLow j
  have hDiag (i : Fin d.n) : NLANodewiseQuotient.complexWord computed.memory (diagonalBase d+2*i.val) =
      (readRect s.memory d.a d.n d.n*readRect s.memory d.b d.n d.n) i i := hD i
  obtain ⟨tc,final,hComplete,htC,hValue,hFinal,hmC,hiC,hrC⟩ := completion_call d computed hCache hSeparated
  have hAll := NLAMatrixLinearForms.chainExecution_append hPrefix hComplete
  refine ⟨tp+tc,final,?_,?_,?_,hFinal,?_,?_,?_⟩
  · simpa only [sources,prefixSources,List.cons_append,List.nil_append] using hAll
  · unfold productClock
    omega
  · funext i j
    rw [hValue i j,hNodeA i,hNodeC j,hDiag i,hN]
    rfl
  · intro x ho hw;exact (hmC x ho).trans (hmP x hw)
  · intro i hi;exact (hiC i (by omega)).trans (hiP i hi)
  · intro i hi;exact (hrC i hi).trans (hrP i hi)

theorem structuredProductProgram_length {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) :
    (structuredProductProgram scheme).length = programSize (sources scheme)+1 := by
  simp [structuredProductProgram,chainCode_length,programSize]

/-- ONE fixed ordinary-array program computes both the displacement numerator
and the true product diagonal before actual equality tests and guarded divisions.
The next client identifies the result with AB under original displacement data. -/
theorem structuredProductProgram_correct {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (d : Data) (s : MachineState) (hp : s.pc = 0) (h : Inputs d s) (hSeparated : OutputSeparated d) :
    ∃ ticks final, execute (structuredProductProgram scheme) ticks s = some final ∧ Halted (structuredProductProgram scheme) final ∧
      final.pc = programSize (sources scheme) ∧ ticks ≤ productClock q R d ∧
      readRect final.memory d.output d.n d.n = productTarget d s.memory ∧ Caches d final ∧
      (∀ x, (x < d.output ∨ d.output+squareWords d ≤ x) →
        (x < freshBase d ∨ workspaceEnd q R d ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 3600 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨t,result,hTrace,ht,hValue,hCache,hm,hi,hr⟩ := product_trace scheme hq d s h hSeparated
  have hNonempty : sources scheme ≠ [] := by simp [sources]
  have he := chainExecution_compile hTrace [] [.halt] (programSize (sources scheme))
  simp only [List.nil_append,List.length_nil,ite_eq_right hNonempty] at he
  have hStart : {s with pc := 0} = s := by rw [←hp]
  rw [hStart] at he
  let final : MachineState := {result with pc := programSize (sources scheme)}
  refine ⟨t,final,he,?_,rfl,ht,hValue,Caches.transfer d hCache (by intro i hlo hhi;rfl),hm,hi,hr⟩
  change (structuredProductProgram scheme)[programSize (sources scheme)]? = some .halt
  rw [structuredProductProgram,List.getElem?_append_right (by simp [chainCode_length,programSize])]
  simp [chainCode_length,programSize]

end NLAStoredStructuredProductRoot
