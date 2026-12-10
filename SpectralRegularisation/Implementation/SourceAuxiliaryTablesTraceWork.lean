module

public import SpectralRegularisation.Implementation.SourceAuxiliaryTablesProgramWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceAuxiliaryTablesTrace
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLASourceAuxiliaryTablesProgram NLASourceAuxiliaryNodeLoop

/-- Actual source auxiliary arrays 8+i/n and12+i/n. The offsets and the
denominator conversion are charged instructions, rather than table inputs. -/
theorem tables_trace (n left right : ℕ) (s : MachineState) (h : Inputs n left right s)
    (hSeparate : left+2*n ≤ right ∨ right+2*n ≤ left) :
    ∃ ticks final, ChainExecution sources s ticks final ∧ ticks ≤ 18*n+22 ∧
      (∀ j<n, final.memory (left+2*j)=8+(j:ℝ)/(n:ℝ) ∧ final.memory (left+2*j+1)=0) ∧
      (∀ j<n, final.memory (right+2*j)=12+(j:ℝ)/(n:ℝ) ∧ final.memory (right+2*j+1)=0) ∧
      (∀ x, (x<left ∨ left+2*n ≤ x) → (x<right ∨ right+2*n ≤ x) → final.memory x=s.memory x) ∧
      (∀ i, 18 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i=s.registers i) := by
  let firstReady := argumentsReady 8 7401 s
  have heFirstArgs := arguments_execute 8 7401 (by decide) {s with pc:=0} rfl
  have hhFirstArgs := arguments_halted 8 7401 {s with pc:=0}
  obtain ⟨hn,hDest,hOffset⟩ := arguments_values 8 7401 n left s h.order h.left_eq
  obtain ⟨tFirst,first,heFirst,hhFirst,hpFirst,htFirst,hvFirst,hmFirst,hPointerFirst,hiFirst,hrFirst⟩ :=
    nodeProgram_correct n left 8 {firstReady with pc:=0} rfl hn hOffset hDest
  have hFirstN : first.indices 7400=n :=
    (hiFirst 7400 (by decide)).trans ((arguments_index_frame 8 7401 s 7400 (by decide)).trans h.order)
  have hFirstRight : first.indices 7402=right :=
    (hiFirst 7402 (by decide)).trans ((arguments_index_frame 8 7401 s 7402 (by decide)).trans h.right_eq)
  let lastReady := argumentsReady 12 7402 first
  have heLastArgs := arguments_execute 12 7402 (by decide) {first with pc:=0} rfl
  have hhLastArgs := arguments_halted 12 7402 {first with pc:=0}
  obtain ⟨hnLast,hDestLast,hOffsetLast⟩ := arguments_values 12 7402 n right first hFirstN hFirstRight
  obtain ⟨tLast,final,heLast,hhLast,hpLast,htLast,hvLast,hmLast,hPointerLast,hiLast,hrLast⟩ :=
    nodeProgram_correct n right 12 {lastReady with pc:=0} rfl hnLast hOffsetLast hDestLast
  have hTail := ChainExecution.cons NLASourceAuxiliaryNodeProgram.nodeProgram [] lastReady final final tLast 0
    heLast hhLast (ChainExecution.nil final)
  have hLastArgsTail := ChainExecution.cons (argumentProgram 12 7402) _ first lastReady final 4 _ heLastArgs hhLastArgs hTail
  have hFirstTail := ChainExecution.cons NLASourceAuxiliaryNodeProgram.nodeProgram _ firstReady first final tFirst _ heFirst hhFirst hLastArgsTail
  have hAll := ChainExecution.cons (argumentProgram 8 7401) _ s firstReady final 4 _ heFirstArgs hhFirstArgs hFirstTail
  refine ⟨tFirst+tLast+12,final,?_,by omega,?_,hvLast,?_,?_,?_⟩
  · convert hAll using 1 <;> first | rfl | omega
  · intro j hj
    have hEven : left+2*j<right ∨ right+2*n ≤ left+2*j := by omega
    have hOdd : left+2*j+1<right ∨ right+2*n ≤ left+2*j+1 := by omega
    constructor
    · exact (hmLast (left+2*j) hEven).trans (hvFirst j hj).1
    · exact (hmLast (left+2*j+1) hOdd).trans (hvFirst j hj).2
  · intro x hl hr
    exact (hmLast x hr).trans (hmFirst x hl)
  · intro i hi
    calc final.indices i = lastReady.indices i := hiLast i hi
         _ = first.indices i := arguments_index_frame 12 7402 first i hi
         _ = firstReady.indices i := hiFirst i hi
         _ = s.indices i := arguments_index_frame 8 7401 s i hi
  · intro i hi
    calc final.registers i = lastReady.registers i := hrLast i (by omega)
         _ = first.registers i := arguments_real_frame 12 7402 first i hi
         _ = firstReady.registers i := hrFirst i (by omega)
         _ = s.registers i := arguments_real_frame 8 7401 s i hi

end NLASourceAuxiliaryTablesTrace
