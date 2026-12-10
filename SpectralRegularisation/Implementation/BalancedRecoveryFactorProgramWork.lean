module

public import SpectralRegularisation.Implementation.BalancedRecoveryFactorOutputWork
public import SpectralRegularisation.Implementation.BalancedRecoveryRawCircleWork
public import SpectralRegularisation.Implementation.BalancedRecoveryClusterPairWork

@[expose] public section

/-! One fixed runtime tag-selected factor program, independent of all inputs. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryFactorProgram
open DeterministicSpectralRegularisation NLABalancedRecoveryTaggedBranch
  NLABalancedRecoveryFactorOutput

def factorProgram (radix power : ℕ) : Program := choiceProgram
  (NLABalancedRecoveryRawCircle.rawProgram radix power)
  (NLABalancedRecoveryClusterPair.pairProgram radix)

theorem input_index_frame (s : MachineState) (i : ℕ) (hi : i∉[32013,32039,32014]) :
    (inputState s).indices i=s.indices i := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
  simp [inputState,Function.update_apply,hi.1,hi.2.1,hi.2.2]

theorem Core.pc_transfer {m k bits tag psrc B : ℕ} {p q : Polynomial ℂ} {c : ℂ}
    {s t : MachineState} (h : Core m k bits tag psrc B p q c s t) (inputPC outputPC : ℕ) :
    Core m k bits tag psrc B p q c {s with pc:=inputPC} {t with pc:=outputPC} := by
  cases h
  constructor <;> assumption

theorem Output.pc_transfer {m k bits tag psrc B : ℕ} {p q : Polynomial ℂ} {c : ℂ}
    {s t : MachineState} (h : Output m k bits tag psrc B p q c s t) (inputPC outputPC : ℕ) :
    Output m k bits tag psrc B p q c {s with pc:=inputPC} {t with pc:=outputPC} := by
  exact ⟨Core.pc_transfer h.core inputPC outputPC,h.source_arg,h.tag_arg⟩

end NLABalancedRecoveryFactorProgram
end
