module

public import SpectralRegularisation.Implementation.PolynomialExpStateWork

@[expose] public section

noncomputable section
namespace NLAPolynomialExpProjection
open DeterministicSpectralRegularisation NLAPolynomialExpProgram NLAPolynomialExpSetup

theorem prepared_pc (k b next : ℕ) (args : List NLANaturalIndexCode.Assignment) (s : MachineState) :
    (prepared k b next args s).pc=address k next := rfl

theorem call_pc (k b next : ℕ) (s : MachineState) : (callResult k b next s).pc=address k next := rfl

theorem call_memory (k b next : ℕ) (s : MachineState) : (callResult k b next s).memory=s.memory := rfl

theorem call_indices (k b next : ℕ) (s : MachineState) : (callResult k b next s).indices=s.indices := rfl

theorem call_registers (k b next : ℕ) (s : MachineState) : (callResult k b next s).registers=s.registers := rfl

end NLAPolynomialExpProjection
