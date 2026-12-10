module

public import SpectralRegularisation.Implementation.BrentKungRoundWork
public import SpectralRegularisation.Implementation.BrentKungBlockCountWork

@[expose] public section

noncomputable section
namespace NLABrentKungLoop
open DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend
open NLABrentKungBlockProgram NLABrentKungBlockSetup NLABrentKungLoopData
open NLABrentKungRound NLABrentKungBlockCount

def roundBudget (backend : UniformBackend) (k : ℕ) : ℝ :=
  backend.constant*((max 1 k:ℕ):ℝ)^backend.exponent+78*((k*k:ℕ):ℝ)+61

theorem roundBudget_positive (backend : UniformBackend) (k : ℕ) : 0 < roundBudget backend k := by
  have hc := backend.constant_positive
  unfold roundBudget
  positivity

/-- The induction index is the least covering chunk count. The program uses
only its actual offset comparison and repeated addition, not this proof index. -/
theorem loop_trace (initial : MachineState) (backend : UniformBackend)
    (k e a b output arena : ℕ) (hk : 0 < k)
    (hA : a+2*k*e ≤ arena) (hB : b+2*e*k ≤ arena) :
    ∀ remaining chunk, chunk+remaining=blockCount e k → ∀ s : MachineState,
      s.pc=address backend 3 → LoopInvariant initial backend k e a b output arena chunk s →
      ∃ ticks final, execute (rootProgram backend) ticks s=some final ∧
        final.pc=address backend 14 ∧
        (ticks:ℝ) ≤ (remaining:ℝ)*roundBudget backend k+1 ∧
        LoopInvariant initial backend k e a b output arena (blockCount e k) final := by
  intro remaining
  induction remaining with
  | zero =>
    intro chunk hCount s hpc h
    have hChunk : chunk=blockCount e k := by omega
    have hNot : ¬s.indices 9016<s.indices 9001 := by
      rw [h.offset,h.layout.inner,hChunk]
      exact not_lt.mpr (count_covers e k hk)
    let final : MachineState := {s with pc := address backend 14}
    have hTrace : execute (rootProgram backend) 1 s=some final := by
      simpa only [if_neg hNot] using guard_execute backend s hpc
    have hInv : LoopInvariant initial backend k e a b output arena (blockCount e k) s := by
      simpa only [hChunk] using h
    refine ⟨1,final,hTrace,rfl,by simp,?_⟩
    exact preserve_invariant hInv rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  | succ remaining ih =>
    intro chunk hCount s hpc h
    have hLess : chunk*k < e := before_count e k chunk hk (by omega)
    obtain ⟨tr,t,hRound,hPc,hClock,hNext⟩ :=
      round_trace initial backend k e a b output arena chunk hk hA hB s hpc h hLess
    obtain ⟨tt,final,hTail,hFinalPc,hTailClock,hFinal⟩ :=
      ih (chunk+1) (by omega) t hPc hNext
    refine ⟨tr+tt,final,?_,hFinalPc,?_,hFinal⟩
    · rw [execute_add,hRound,Option.bind_some]
      exact hTail
    · have hRoundClock : (tr:ℝ) ≤ roundBudget backend k := hClock
      simp only [Nat.cast_add,Nat.cast_one]
      linarith only [hRoundClock,hTailClock]

end NLABrentKungLoop
