module

public import SpectralRegularisation.Implementation.BrentKungInverseRepresentativeGcdCallWork

@[expose] public section

noncomputable section
namespace NLABrentKungInverseRepresentativeTransport
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAExternalUniformMatrixBackend
 NLABrentKungInverseRepresentativeProgram NLABrentKungInverseRepresentativeSetup

theorem setup_execution (backend : UniformBackend) (radix stage next : ℕ) (args : List Assignment)
 (hb : stage<7) (hBlock : block backend radix stage=call backend radix stage next (program args))
 (s : MachineState) (hpc : s.pc=address backend radix stage) :
 execute (inverseRepresentativeProgram backend radix) (args.length+1) s=
   some (prepared backend radix stage next args s) := by
 obtain ⟨he,hh,hp⟩ := program_correct args {s with pc := 0} rfl
 exact execute_call backend radix stage next (program args) hb hBlock s _ hpc args.length he hh

theorem prepared_memory (backend : UniformBackend) (radix stage next : ℕ) (args : List Assignment) (s : MachineState) :
 (prepared backend radix stage next args s).memory=s.memory := by
 dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
 rw [run_memory]

theorem prepared_registers (backend : UniformBackend) (radix stage next : ℕ) (args : List Assignment) (s : MachineState) :
 (prepared backend radix stage next args s).registers=s.registers := by
 dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
 rw [run_reals]

theorem prepared_index (backend : UniformBackend) (radix stage next r : ℕ) (args : List Assignment)
 (s : MachineState) (hOut : ∀ x∈args,r≠destination x) :
 (prepared backend radix stage next args s).indices r=s.indices r := by
 dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
 exact run_index_outside args {s with pc := 0} r hOut


theorem inputs_of_frame (NP NV e a b m B : ℕ) (s t : MachineState)
    (h : Inputs NP NV e a b m B s)
    (hFrame : ∀ r, 26000 ≤ r → t.indices r=s.indices r) :
    Inputs NP NV e a b m B t := by
  exact ⟨(hFrame 26000 (by decide)).trans h.numerator_count,
    (hFrame 26001 (by decide)).trans h.denominator_count,
    (hFrame 26002 (by decide)).trans h.degree,
    (hFrame 26003 (by decide)).trans h.numerator,
    (hFrame 26004 (by decide)).trans h.denominator,
    (hFrame 26005 (by decide)).trans h.modulus,
    (hFrame 26006 (by decide)).trans h.arena⟩

theorem cache_of_frame (power NP NV e a b m B : ℕ) (s t : MachineState)
    (h : Cache power NP NV e a b m B s)
    (hFrame : ∀ r, 26000 ≤ r → t.indices r=s.indices r) :
    Cache power NP NV e a b m B t := by
  exact ⟨inputs_of_frame _ _ _ _ _ _ _ _ _ h.toInputs hFrame,
    (hFrame 26100 (by decide)).trans h.one,
    (hFrame 26101 (by decide)).trans h.two,
    (hFrame 26102 (by decide)).trans h.modulus_count,
    (hFrame 26103 (by decide)).trans h.node_arena,
    (hFrame 26104 (by decide)).trans h.gcd_arena,
    (hFrame 26105 (by decide)).trans h.multiplier⟩

end NLABrentKungInverseRepresentativeTransport
end
