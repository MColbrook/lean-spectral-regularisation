module

public import SpectralRegularisation.Implementation.FastL1RawRootWork
public import SpectralRegularisation.Implementation.FastL1GapGeometryWork

@[expose] public section

/-! Exact approved raw fast-neighbor endpoint. The companion attainment,
squared Euclidean comparison and absolute2sqrt2 perturbation theorems
are checked in the imported geometry modules. The fixed program has
2119 instructions, C=5000 and an arena of128n ordinary REAL words. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1Nearest
open DeterministicSpectralRegularisation

theorem exists_fixed_fast_l1_nearest :
    ∃ (p : Program) (C M : ℕ),0<C ∧ 0<M ∧
      ∀ initial : MachineState,initial.pc=0 → 2 ≤ initial.indices 0 →
        initial.indices 114001+2*initial.indices 0 ≤ initial.indices 31 →
        ∃ ticks final,execute p ticks initial=some final ∧ Halted p final ∧
          ticks ≤ C*(initial.indices 0+1)*(Nat.clog 2 (initial.indices 0+1)+1) ∧
          final.indices 114300=initial.indices 31 ∧
          final.indices 31=initial.indices 31+M*initial.indices 0 ∧
          (∀ i,i < initial.indices 0 →
            final.memory (final.indices 114300+i)=
              gap (initial.indices 0) initial.memory (initial.indices 114001) i) ∧
          (∀ a,a < initial.indices 31 ∨ final.indices 31 ≤ a → final.memory a=initial.memory a) ∧
          (∀ i,i≠31 → (i<114300 ∨ 115000 ≤ i) → final.indices i=initial.indices i) ∧
          (∀ i,24 ≤ i → final.registers i=initial.registers i) := by
  refine ⟨NLAFastL1RawProgram.rawProgram,5000,128,by decide,by decide,?_⟩
  intro initial hp hn hSpan
  exact NLAFastL1RawRoot.rawProgram_correct initial hp hn hSpan

end NLAFastL1Nearest
end
