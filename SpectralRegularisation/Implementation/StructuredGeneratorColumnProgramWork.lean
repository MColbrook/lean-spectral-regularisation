module

public import SpectralRegularisation
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork
public import SpectralRegularisation.Implementation.RectangularTransposeRootWork
public import SpectralRegularisation.Implementation.StructuredGeneratorRowPaddingWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredGeneratorColumnProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

structure Inputs (n N w source output : ℕ) (s : MachineState) : Prop where
  old_rows : s.indices 6500=n
  new_rows : s.indices 6501=N
  width : s.indices 6502=w
  source_eq : s.indices 6503=source
  output_eq : s.indices 6504=output

def transposeCopy (n N w source output : ℕ) : ℕ := source+output+2*N*w
def paddedCopy (n N w source output : ℕ) : ℕ :=
  NLARectangularConjugateTranspose.workspaceEnd w n source (transposeCopy n N w source output)
def finish (n N w source output : ℕ) : ℕ :=
  NLARectangularConjugateTranspose.workspaceEnd N w (paddedCopy n N w source output) output

/-- Fresh intermediate index slots make the charged allocation arithmetic a
syntactically safe SSA sequence; no large address region is cleared. -/
def setupArguments : List Assignment := [
  .literal 6520 0,.literal 6521 2,
  .mul 6540 6500 6502,.mul 6508 6540 6521,
  .mul 6541 6501 6502,.mul 6509 6541 6521,
  .add 6542 6503 6504,.add 6505 6542 6509,
  .add 6543 6502 6500,.mul 6544 6543 6543,.mul 6545 6544 6521,.mul 6546 6545 6521,
  .add 6547 6503 6505,.add 6548 6547 6508,.add 6506 6548 6546,
  .add 6549 6501 6502,.mul 6550 6549 6549,.mul 6551 6550 6521,.mul 6552 6551 6521,
  .add 6553 6506 6504,.add 6554 6553 6509,.add 6507 6554 6552]

def firstArguments : List Assignment :=
  [.add 1500 6502 6520,.add 1501 6500 6520,.add 1502 6503 6520,.add 1503 6505 6520]

def rowArguments : List Assignment :=
  [.add 6400 6508 6520,.add 6401 6509 6520,.add 6402 6505 6520,.add 6403 6506 6520]

def lastArguments : List Assignment :=
  [.add 1500 6501 6520,.add 1501 6502 6520,.add 1502 6506 6520,.add 1503 6504 6520]

def sources : List Program := [program setupArguments,program firstArguments,
  NLARectangularConjugateTranspose.transposeProgram,program rowArguments,
  NLAStructuredWordPaddingProgram.padProgram,program lastArguments,
  NLARectangularConjugateTranspose.transposeProgram]

def columnProgram : Program := chainCode sources 0 (programSize sources)++[.halt]

def clock (n N w : ℕ) : ℕ := 80*(n+w+1)^2+12*N*w+80*(N+w+1)^2+63

structure Caches (n N w source output : ℕ) (s : MachineState) : Prop extends Inputs n N w source output s where
  copy_eq : s.indices 6505=transposeCopy n N w source output
  padded_eq : s.indices 6506=paddedCopy n N w source output
  finish_eq : s.indices 6507=finish n N w source output
  old_words : s.indices 6508=2*n*w
  new_words : s.indices 6509=2*N*w
  zero : s.indices 6520=0

theorem setup_safe : NLANaturalIndexSSA.Safe setupArguments := by
  decide

theorem setup_input_frame (s : MachineState) (i : ℕ) (hlo : 6500 ≤ i) (hhi : i ≤ 6504) :
    (run setupArguments {s with pc:=0}).indices i=s.indices i := by
  apply run_index_outside
  simp [setupArguments,destination]
  omega

theorem setup_high_frame (s : MachineState) (i : ℕ) (hi : 6600 ≤ i) :
    (run setupArguments {s with pc:=0}).indices i=s.indices i := by
  apply run_index_outside
  simp [setupArguments,destination]
  omega

theorem setup_values (n N w source output : ℕ) (s : MachineState) (h : Inputs n N w source output s) :
    Caches n N w source output (run setupArguments {s with pc:=0}) := by
  let t := run setupArguments {s with pc:=0}
  have hEq (a : Assignment) (ha : a∈setupArguments) : t.indices (destination a)=value a t.indices :=
    NLANaturalIndexSSA.run_equations setupArguments setup_safe {s with pc:=0} a ha
  have h0 : t.indices 6520=0 := hEq (.literal 6520 0) (by simp [setupArguments])
  have h1 : t.indices 6521=2 := hEq (.literal 6521 2) (by simp [setupArguments])
  have h2 : t.indices 6540=t.indices 6500*t.indices 6502 := hEq (.mul 6540 6500 6502) (by simp [setupArguments])
  have h3 : t.indices 6508=t.indices 6540*t.indices 6521 := hEq (.mul 6508 6540 6521) (by simp [setupArguments])
  have h4 : t.indices 6541=t.indices 6501*t.indices 6502 := hEq (.mul 6541 6501 6502) (by simp [setupArguments])
  have h5 : t.indices 6509=t.indices 6541*t.indices 6521 := hEq (.mul 6509 6541 6521) (by simp [setupArguments])
  have h6 : t.indices 6542=t.indices 6503+t.indices 6504 := hEq (.add 6542 6503 6504) (by simp [setupArguments])
  have h7 : t.indices 6505=t.indices 6542+t.indices 6509 := hEq (.add 6505 6542 6509) (by simp [setupArguments])
  have h8 : t.indices 6543=t.indices 6502+t.indices 6500 := hEq (.add 6543 6502 6500) (by simp [setupArguments])
  have h9 : t.indices 6544=t.indices 6543*t.indices 6543 := hEq (.mul 6544 6543 6543) (by simp [setupArguments])
  have h10 : t.indices 6545=t.indices 6544*t.indices 6521 := hEq (.mul 6545 6544 6521) (by simp [setupArguments])
  have h11 : t.indices 6546=t.indices 6545*t.indices 6521 := hEq (.mul 6546 6545 6521) (by simp [setupArguments])
  have h12 : t.indices 6547=t.indices 6503+t.indices 6505 := hEq (.add 6547 6503 6505) (by simp [setupArguments])
  have h13 : t.indices 6548=t.indices 6547+t.indices 6508 := hEq (.add 6548 6547 6508) (by simp [setupArguments])
  have h14 : t.indices 6506=t.indices 6548+t.indices 6546 := hEq (.add 6506 6548 6546) (by simp [setupArguments])
  have h15 : t.indices 6549=t.indices 6501+t.indices 6502 := hEq (.add 6549 6501 6502) (by simp [setupArguments])
  have h16 : t.indices 6550=t.indices 6549*t.indices 6549 := hEq (.mul 6550 6549 6549) (by simp [setupArguments])
  have h17 : t.indices 6551=t.indices 6550*t.indices 6521 := hEq (.mul 6551 6550 6521) (by simp [setupArguments])
  have h18 : t.indices 6552=t.indices 6551*t.indices 6521 := hEq (.mul 6552 6551 6521) (by simp [setupArguments])
  have h19 : t.indices 6553=t.indices 6506+t.indices 6504 := hEq (.add 6553 6506 6504) (by simp [setupArguments])
  have h20 : t.indices 6554=t.indices 6553+t.indices 6509 := hEq (.add 6554 6553 6509) (by simp [setupArguments])
  have h21 : t.indices 6507=t.indices 6554+t.indices 6552 := hEq (.add 6507 6554 6552) (by simp [setupArguments])
  have hInputs : Inputs n N w source output t :=
    ⟨(setup_input_frame s 6500 (by decide) (by decide)).trans h.old_rows,
      (setup_input_frame s 6501 (by decide) (by decide)).trans h.new_rows,
      (setup_input_frame s 6502 (by decide) (by decide)).trans h.width,
      (setup_input_frame s 6503 (by decide) (by decide)).trans h.source_eq,
      (setup_input_frame s 6504 (by decide) (by decide)).trans h.output_eq⟩
  change Caches n N w source output t
  refine ⟨hInputs,?_,?_,?_,?_,?_,h0⟩
  all_goals try dsimp only [transposeCopy,paddedCopy,finish,NLARectangularConjugateTranspose.workspaceEnd,
      NLARectangularConjugateTranspose.transposeBase,NLARectangularConjugateTranspose.freshBase,
      NLARectangularConjugateTranspose.side]
  all_goals try simp only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,
      hInputs.old_rows,hInputs.new_rows,hInputs.width,hInputs.source_eq,hInputs.output_eq]
  all_goals ring

end NLAStructuredGeneratorColumnProgram

