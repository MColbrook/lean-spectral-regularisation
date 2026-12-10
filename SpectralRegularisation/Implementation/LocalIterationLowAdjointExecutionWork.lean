module

public import SpectralRegularisation.Implementation.LocalIterationLowAdjointInitialWork
public import SpectralRegularisation.Implementation.LocalIterationLowAdjointLoopWork

@[expose] public section

/-! Actual linear rectangular adjoint endpoint. Every loop body comes
from the executed gather/conjugation call, including all zero dimensions.
Its temporary116xxx scratch is explicitly excluded from this internal
frame and must be restored by the complete factor's actual wrapper. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowAdjointExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLALocalIterationLowAdjointProgram NLALocalIterationLowAdjointData
open NLALocalIterationLowAdjointInitial NLALocalIterationLowAdjointLoop

theorem result_output_pc {rows cols S T D : ℕ} {initial final : MachineState}
    (h : Result rows cols S T D initial final) (pc : ℕ) :
    Result rows cols S T D initial {final with pc:=pc} := by
  exact ⟨h.words,h.memory,h.indices,h.registers,by exact {h.inputs with}⟩

theorem adjointProgram_correct (rows cols S T D : ℕ) (initial : MachineState) (hpc : initial.pc=0)
    (hi : Inputs rows cols S T D initial)
    (hs : S+2*(rows*cols)+2*cols <= T) (hb : T+2*rows <= D) :
    ∃ ticks final,execute adjointProgram ticks initial=some final ∧ Halted adjointProgram final ∧
      ticks <= clock rows cols ∧ Result rows cols S T D initial final := by
  let a:=run initialAssignments {initial with pc:=0}
  obtain ⟨heA,hhA,_⟩:=program_correct initialAssignments {initial with pc:=0} rfl
  have hi0 : Inputs rows cols S T D {initial with pc:=0}:=by exact {hi with}
  have hc : Cache rows cols S T D 0 {a with pc:=0} := by
    have h:=initial_cache hi0
    exact {h with}
  have hp : Prefix rows cols S T D 0 initial {a with pc:=0} := by
    have h:=initial_prefix rows cols S T D {initial with pc:=0}
    exact {h with}
  obtain ⟨tl,l,heL,hhL,htL,hcL,hpL⟩:=loop_correct rows cols S T D initial {a with pc:=0}
    rfl hc hp hs hb
  have hResult : Result rows cols S T D initial l :=
    ⟨fun i j=>hpL.words i i.isLt j,hpL.memory,hpL.indices,hpL.registers,hcL.toInputs⟩
  let ticks:=4+1+(tl+1+0)
  have hTrace : ChainExecution sources initial ticks l:=
    .cons _ _ initial a l 4 _ heA hhA (.cons _ [] a l l tl 0 heL hhL (.nil l))
  refine ⟨ticks,{l with pc:=size},chain_executes initial l ticks hpc hTrace,
    adjoint_halted _ rfl,?_,result_output_pc hResult size⟩
  dsimp [ticks,clock]
  omega

end NLALocalIterationLowAdjointExecution
end
