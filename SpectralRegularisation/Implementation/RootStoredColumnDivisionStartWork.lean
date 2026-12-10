module

public import SpectralRegularisation.Implementation.RootStoredColumnDivisionInitialWork
public import SpectralRegularisation.Implementation.RootStoredColumnDivisionCacheWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootStoredColumnDivision
open DeterministicSpectralRegularisation NLANaturalIndexCode

theorem first_inputs {r c src fac : ℕ} (s : MachineState) (hi : Inputs r c src fac s) :
    NLAOrdinaryRectangularTransposeData.Inputs r c src (s.indices 31+2*c) (run initialAssignments s) := by
  have h:=initial_cache s hi
  let f:=(run initialAssignments s).indices
  have copy (d k : ℕ) (hm : Assignment.add d k 125090 ∈ initialAssignments) : f d=f k := by
    have he:=NLANaturalIndexSSA.run_equations initialAssignments initial_safe s _ hm
    change f d=f k+f 125090 at he
    have hz : f 125090=0 := h.zero
    simpa only [hz,Nat.add_zero] using he
  exact ⟨(copy _ _ (by decide)).trans h.inputs.rows_eq,(copy _ _ (by decide)).trans h.inputs.cols_eq,
    (copy _ _ (by decide)).trans h.inputs.source_eq,(copy _ _ (by decide)).trans h.temporary⟩

theorem initial_stage (r c src fac : ℕ) (o : MachineState) (hi : Inputs r c src fac o) :
    ∃ a,execute (NLANaturalIndexCode.program initialAssignments) 40 {o with pc:=0}=some a ∧
      Halted (NLANaturalIndexCode.program initialAssignments) a ∧ Cache r c src fac o a ∧ Frame r c o a ∧
      a.memory=o.memory ∧ NLAOrdinaryRectangularTransposeData.Inputs r c src (o.indices 31+2*c) a := by
  let s : MachineState:={o with pc:=0}
  let a:=run initialAssignments s
  have hp : s.pc=0 := rfl
  have hiS : Inputs r c src fac s := {hi with}
  have he:=NLANaturalIndexCode.program_correct initialAssignments s hp
  have hc:=initial_cache s hiS
  have hm : a.memory=o.memory := run_memory _ s
  have hr : a.registers=o.registers := run_reals _ s
  refine ⟨a,?_,he.2.1,?_,?_,hm,first_inputs s hiS⟩
  · simpa only [assignment_lengths.1] using he.1
  · exact {hc with}
  · refine ⟨fun x _=>congrFun hm x,?_,fun i _=>congrFun hr i⟩
    intro i hi
    unfold Outside at hi
    exact initial_frame_index s i (by omega) (by omega)

end NLARootStoredColumnDivision
end
