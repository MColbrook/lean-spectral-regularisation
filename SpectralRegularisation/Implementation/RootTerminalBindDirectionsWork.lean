module

public import SpectralRegularisation.Implementation.RootTerminalSourceNominalsWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsCoordinateTailWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalAdjust
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootTerminalNominal
  NLAIndividualMatrixVector NLAIndividualAllocatedDirectionsState NLARootLiteralFirstSelection

/-- From the saved first reference, bind the two nominal arrays and the
old B,X,W,lambda to the ordinary pencil and coordinate-adjustment slots. -/
def args : List Assignment := [.literal 6 0,.add 0 129020 6,.add 110001 129022 6,.add 110002 129023 6,
  .add 110003 129027 6,.add 120000 129020 6,.add 120001 129025 6,.add 120002 129022 6,
  .add 120003 129023 6,.add 120004 129026 6,.literal 7 4,.mul 7 7 129020,.add 129028 129024 7,
  .literal 7 8,.mul 7 7 129020,.add 129029 129024 7,.literal 7 10,.mul 7 7 129020,.add 31 129024 7]
def prepared (f : MachineState) := run args {f with pc:=0}

structure Bound (n : ℕ) (s initial : MachineState) : Prop where
  dim : initial.indices 0=n
  x : initial.indices 110001=s.indices 120002
  w : initial.indices 110002=s.indices 120003
  b : initial.indices 120001=s.indices 120001
  xold : initial.indices 120002=s.indices 120002
  wold : initial.indices 120003=s.indices 120003
  nodes : initial.indices 120004=s.indices 120004
  front : initial.indices 31=s.indices 31+10*n
  usrc : initial.indices 129028=s.indices 31+4*n
  vsrc : initial.indices 129029=s.indices 31+8*n

theorem args_correct {n : ℕ} {s f : MachineState} {i : Fin n} (h : SourceNominals n s f i) :
    execute (program args) 19 {f with pc:=0}=some (prepared f) ∧ Halted (program args) (prepared f) ∧
    Bound n s (prepared f) ∧ (prepared f).memory=f.memory ∧ (prepared f).registers=f.registers := by
  have e:=program_correct args {f with pc:=0} rfl
  refine ⟨e.1,e.2.1,?_,run_memory _ _,run_reals _ _⟩
  constructor <;>
    simp [prepared,args,run,applyAssignment,destination,value,h.cached_n,h.cached_i,h.cached_X,h.cached_W,
      h.cached_front,h.cached_B,h.cached_nodes,h.cached_weights]

end NLARootTerminalAdjust
end
