module

public import SpectralRegularisation.Implementation.StructuredProductNumeratorSetupWork
public import SpectralRegularisation.Implementation.StructuredProductKernelCallsWork

@[expose] public section

noncomputable section
namespace NLAStructuredProductNumeratorTail
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLARectangularCropRoot NLAStructuredProductNumeratorProgram NLAStructuredProductNumeratorSetup
open NLASkinnyDenseSetup (readRect_low_frame)

def tailSources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program := [
  program firstArguments,NLAUniformThinProductProgram.thinProductProgram scheme,
  program secondArguments,NLAUniformThinProductProgram.thinProductProgram scheme,
  program additionArguments,NLARealWordAdd.addProgram]

def tailEnd (q R : ℕ) (d : Data) : ℕ := max (temporaryEnd d)
  (max (NLAUniformThinProductGridInvariant.workspaceEnd q R d.n d.w d.ua (freshBase d) (firstBase d))
    (NLAUniformThinProductGridInvariant.workspaceEnd q R d.n d.w (aubBase d) d.vb (secondBase d)))

theorem tail_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (d : Data) (s : MachineState) (h : Caches d s) :
    ∃ ticks final, ChainExecution (tailSources scheme) s ticks final ∧
      ticks ≤ 2*NLAUniformThinProductRoot.rootClock q R d.n d.w+18*d.n*d.n+27 ∧
      readRect final.memory d.output d.n d.n =
        readRect s.memory d.ua d.n d.w*readRect s.memory (freshBase d) d.w d.n+
          readRect s.memory (aubBase d) d.n d.w*readRect s.memory d.vb d.w d.n ∧
      Caches d final ∧
      (∀ x, (x < d.output ∨ d.output+squareWords d ≤ x) →
        (x < freshBase d ∨ tailEnd q R d ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 3000 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  have hFirstArgs : NLAUniformThinProductSetup.RawInputs d.n d.w d.ua (freshBase d) (firstBase d)
      (run firstArguments {s with pc := 0}) := by
    constructor <;> simp [firstArguments,run,applyAssignment,value,destination,
      h.n_eq,h.w_eq,h.ua_eq,h.fresh_eq,h.first_eq,h.zero]
  have hFirstFrame (i : ℕ) (hi : 3000 ≤ i) :
      (run firstArguments {s with pc := 0}).indices i = s.indices i := by
    apply run_index_outside
    simp [firstArguments,destination]
    omega
  obtain ⟨tf,first,heF,htF,hF,hmF,hiF,hrF⟩ := NLAStructuredProductKernelCalls.thin_call scheme hq
    firstArguments d.n d.w d.ua (freshBase d) (firstBase d) s hFirstArgs hFirstFrame
  have hFC : Caches d first := Caches.transfer d h (by intro i hlo hhi;exact hiF i hlo)
  have hFreshF : firstBase d ≤ NLAUniformThinProductSetup.freshBase d.n d.w d.ua (freshBase d) (firstBase d) :=
    (Nat.le_add_right _ _).trans (le_max_right _ _)
  have hLowF (x : ℕ) (hx : x < firstBase d) : first.memory x = s.memory x :=
    hmF x (Or.inl hx) (Or.inl (hx.trans_le hFreshF))
  have hAUB := readRect_low_frame s.memory first.memory (aubBase d) d.n d.w (firstBase d)
    (by simp [firstBase,thinWords]) hLowF
  have hVB := readRect_low_frame s.memory first.memory d.vb d.w d.n (firstBase d)
    (by have hh := (original_ends_before_fresh d).2.2.2.2.2.1
        have ho := (temporary_order d).1.trans (temporary_order d).2.1
        simpa only [thinWords,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hh.trans ho) hLowF
  have hSecondArgs : NLAUniformThinProductSetup.RawInputs d.n d.w (aubBase d) d.vb (secondBase d)
      (run secondArguments {first with pc := 0}) := by
    constructor <;> simp [secondArguments,run,applyAssignment,value,destination,
      hFC.n_eq,hFC.w_eq,hFC.aub_eq,hFC.vb_eq,hFC.second_eq,hFC.zero]
  have hSecondFrame (i : ℕ) (hi : 3000 ≤ i) :
      (run secondArguments {first with pc := 0}).indices i = first.indices i := by
    apply run_index_outside
    simp [secondArguments,destination]
    omega
  obtain ⟨ts,second,heS,htS,hS,hmS,hiS,hrS⟩ := NLAStructuredProductKernelCalls.thin_call scheme hq
    secondArguments d.n d.w (aubBase d) d.vb (secondBase d) first hSecondArgs hSecondFrame
  rw [hAUB,hVB] at hS
  have hSC : Caches d second := Caches.transfer d hFC (by intro i hlo hhi;exact hiS i hlo)
  have hFreshS : secondBase d ≤ NLAUniformThinProductSetup.freshBase d.n d.w (aubBase d) d.vb (secondBase d) :=
    (Nat.le_add_right _ _).trans (le_max_right _ _)
  have hLowS (x : ℕ) (hx : x < secondBase d) : second.memory x = first.memory x :=
    hmS x (Or.inl hx) (Or.inl (hx.trans_le hFreshS))
  have hFirstFinal := readRect_low_frame first.memory second.memory (firstBase d) d.n d.n (secondBase d)
    (by simp [secondBase,squareWords]) hLowS
  rw [hF] at hFirstFinal
  have hAddArgs : (run additionArguments {second with pc := 0}).indices 0 = 2*d.n*d.n ∧
      (run additionArguments {second with pc := 0}).indices 15 = firstBase d ∧
      (run additionArguments {second with pc := 0}).indices 16 = secondBase d ∧
      (run additionArguments {second with pc := 0}).indices 17 = d.output := by
    simp [additionArguments,run,applyAssignment,value,destination,hSC.square_eq,hSC.first_eq,
      hSC.second_eq,hSC.output_eq,hSC.zero,squareWords]
  have hAddFrame (i : ℕ) (hi : 3000 ≤ i) :
      (run additionArguments {second with pc := 0}).indices i = second.indices i := by
    apply run_index_outside
    simp [additionArguments,destination]
    omega
  have hOut := (original_ends_before_fresh d).2.2.2.2.2.2
  have hBeforeF : freshBase d ≤ firstBase d := (temporary_order d).1.trans (temporary_order d).2.1
  have hBeforeS : freshBase d ≤ secondBase d := hBeforeF.trans (temporary_order d).2.2.1
  obtain ⟨ta,final,heA,htA,hA,hmA,hiA,hrA⟩ := NLAStructuredProductKernelCalls.addition_call
    additionArguments d.n (firstBase d) (secondBase d) d.output second hAddArgs hAddFrame
      (Or.inl (by simpa only [squareWords] using hOut.trans hBeforeF))
      (Or.inl (by simpa only [squareWords] using hOut.trans hBeforeS))
  rw [hFirstFinal,hS] at hA
  have hAll := NLAMatrixLinearForms.chainExecution_append
    (NLAMatrixLinearForms.chainExecution_append heF heS) heA
  refine ⟨tf+ts+ta,final,?_,?_,hA,Caches.transfer d hSC (by intro i hlo hhi;exact hiA i hlo),?_,?_,?_⟩
  · simpa only [tailSources,List.cons_append,List.nil_append] using hAll
  · change tf ≤ NLAUniformThinProductRoot.rootClock q R d.n d.w+5+2 at htF
    change ts ≤ NLAUniformThinProductRoot.rootClock q R d.n d.w+5+2 at htS
    change ta ≤ 18*d.n*d.n+4+9 at htA
    omega
  · intro x ho hw
    have hAfterAdd := hmA x (by simpa only [squareWords] using ho)
    rcases hw with hx|hx
    · exact hAfterAdd.trans ((hLowS x (hx.trans_le hBeforeS)).trans (hLowF x (hx.trans_le hBeforeF)))
    · have hEnd : temporaryEnd d ≤ x := (le_max_left _ _).trans hx
      have hEF : NLAUniformThinProductGridInvariant.workspaceEnd q R d.n d.w d.ua (freshBase d) (firstBase d) ≤ x :=
        (le_max_left _ _).trans ((le_max_right _ _).trans hx)
      have hES : NLAUniformThinProductGridInvariant.workspaceEnd q R d.n d.w (aubBase d) d.vb (secondBase d) ≤ x :=
        (le_max_right _ _).trans ((le_max_right _ _).trans hx)
      have hoS : secondBase d+2*d.n*d.n ≤ x := by simpa only [temporaryEnd,squareWords] using hEnd
      have hoF : firstBase d+2*d.n*d.n ≤ x := by
        have hb := (temporary_order d).2.2.2
        change secondBase d ≤ temporaryEnd d at hb
        change secondBase d ≤ x
        exact hb.trans hEnd
      exact hAfterAdd.trans ((hmS x (Or.inr hoS) (Or.inr hES)).trans (hmF x (Or.inr hoF) (Or.inr hEF)))
  · intro i hi
    exact (hiA i hi).trans ((hiS i hi).trans (hiF i hi))
  · intro i hi
    exact (hrA i hi).trans ((hrS i hi).trans (hrF i hi))

end NLAStructuredProductNumeratorTail
