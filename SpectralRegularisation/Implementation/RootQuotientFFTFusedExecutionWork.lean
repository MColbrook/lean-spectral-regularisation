module

public import SpectralRegularisation.Implementation.RootQuotientFFTFusedBodyWork
public import SpectralRegularisation.Implementation.RootQuotientFFTFusedInvariantWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootQuotientFFTFusedButterfly
open DeterministicSpectralRegularisation

theorem loop_execute (D shift A B C E : ℕ) (initial : MachineState) (remaining : ℕ) :
    ∀j s,j+remaining=D → Valid D shift A B C E initial j s →
    ∃final,execute program (29*remaining+3*(shift-j)+1) s=some final ∧
      Halted program final ∧ final.pc=38 ∧ Result D shift A B C E initial final := by
  induction remaining with
  | zero =>
    intro j s hj hs
    have hjD : j=D := by omega
    subst j
    refine ⟨{s with pc:=38},?_,halt_state s,rfl,finish_result _ _ _ _ _ _ initial s hs⟩
    have hz : shift-D=0 := Nat.sub_eq_zero_of_le hs.inputs.shiftBound
    simpa [hz] using finish_execute s hs.pc_eq (by rw [hs.counter,hs.inputs.count])
  | succ remaining ih =>
    intro j s hj hs
    have hlt : j < D := by omega
    have hb : execute program (29+(if j < shift then 3 else 0)) s=
        some (bodyResult s) := by
      simpa [hs.counter,hs.inputs.shiftWord] using
        body_execute s hs.pc_eq (by rw [hs.counter,hs.inputs.count]; exact hlt)
    have hv:=body_valid _ _ _ _ _ _ initial s j hs hlt
    obtain ⟨final,he,hh,hpc,hresult⟩:=ih (j+1) (bodyResult s) (by omega) hv
    refine ⟨final,?_,hh,hpc,hresult⟩
    have ht : 29*(remaining+1)+3*(shift-j)+1=
        (29+(if j < shift then 3 else 0))+(29*remaining+3*(shift-(j+1))+1) := by
      by_cases h : j < shift
      · simp only [if_pos h]
        omega
      · simp only [if_neg h]
        omega
    rw [ht,execute_add,hb,Option.bind_some]
    exact he

theorem fusedProgram_correct (D shift A B C E : ℕ) (s : MachineState)
    (hp : s.pc=0) (hi : InputData D shift A B C E s) :
    ∃final,execute program (29*D+3*shift+5) s=some final ∧
      Halted program final ∧ final.pc=38 ∧ Result D shift A B C E s final := by
  obtain ⟨final,he,hh,hpc,hr⟩:=loop_execute D shift A B C E s D
    0 (initialized s) (by omega) (initialized_valid _ _ _ _ _ _ s hi)
  refine ⟨final,?_,hh,hpc,hr⟩
  rw [show 29*D+3*shift+5=4+(29*D+3*(shift-0)+1) by omega,
    execute_add,initialize_execute s hp,Option.bind_some]
  exact he

theorem fusedProgram_clock_bound (D shift A B C E : ℕ) (s : MachineState)
    (hi : InputData D shift A B C E s) :
    29*D+3*shift+5 ≤ 32*D+5 := by
  have hs:=hi.shiftBound
  omega

theorem fusedProgram_in_caller (before after : Program) (stop : Instruction)
    (D shift A B C E : ℕ) (s : MachineState) (hp : s.pc=before.length)
    (hi : InputData D shift A B C E s) :
    ∃final,execute (embedProgram before program after stop) (29*D+3*shift+5) s=
        some final ∧
      (embedProgram before program after stop)[final.pc]?=some stop ∧
      final.pc=before.length+38 ∧ Result D shift A B C E s final := by
  let initial : MachineState:={s with pc:=0}
  have hii : InputData D shift A B C E initial := by
    apply inputData_of_frame _ _ _ _ _ _ s initial hi
    intro r hr
    rfl
  obtain ⟨final,he,hh,hpc,hr⟩:=fusedProgram_correct D shift A B C E initial rfl hii
  have hs : relocateState before.length initial=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hp]
  have ht:=embedProgram_execute before program after stop
    (29*D+3*shift+5) initial final he
  rw [hs] at ht
  refine ⟨relocateState before.length final,ht,
    embedProgram_halt_target before program after stop final hh,
    congrArg (before.length+·) hpc,?_⟩
  constructor
  · apply inputData_of_frame _ _ _ _ _ _ final _ hr.inputs
    intro r h
    rfl
  · exact hr.counter
  · exact hr.plus
  · exact hr.minus
  · exact hr.memoryFrame
  · exact hr.indexFrame
  · exact hr.realFrame

end NLARootQuotientFFTFusedButterfly
end
