module

/- Attributed higher-client port of OrdinaryRectangularProductControlWork; original guarded
source SHA256 d56552e5e357de6595f864236b85b62f6005458b49b42c6683da66fbf9302eee. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.FFTClientOrdinaryRectangularProductMetadataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientOrdinaryRectangularProductControl
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientOrdinaryRectangularProductProgram NLAFFTClientOrdinaryRectangularProductCalls

theorem matrixProgram_length : matrixProgram.length=67 := by decide

theorem row_fetch : matrixProgram[address 1]?=
    some (.indexBranchLT 47005 47000 (address 2) (address 8)) := rfl

theorem column_fetch : matrixProgram[address 3]?=
    some (.indexBranchLT 47006 47001 (address 4) (address 7)) := rfl

theorem row_guard (s : MachineState) (hp : s.pc=address 1) :
    execute matrixProgram 1 s=some
      {s with pc:=if s.indices 47005 < s.indices 47000 then address 2 else address 8} := by
  by_cases h : s.indices 47005 < s.indices 47000 <;>
    simp [execute,step,hp,row_fetch,h]

theorem column_guard (s : MachineState) (hp : s.pc=address 3) :
    execute matrixProgram 1 s=some
      {s with pc:=if s.indices 47006 < s.indices 47001 then address 4 else address 7} := by
  by_cases h : s.indices 47006 < s.indices 47001 <;>
    simp [execute,step,hp,column_fetch,h]

theorem callResult_pc (b next : ℕ) (s : MachineState) :
    (callResult b next s).pc=address next := rfl

theorem callResult_memory (b next : ℕ) (s : MachineState) :
    (callResult b next s).memory=s.memory := rfl

theorem callResult_indices (b next r : ℕ) (s : MachineState) :
    (callResult b next s).indices r=s.indices r := rfl

theorem callResult_registers (b next r : ℕ) (s : MachineState) :
    (callResult b next s).registers r=s.registers r := rfl

end NLAFFTClientOrdinaryRectangularProductControl
