module

public import SpectralRegularisation.Implementation.FastL1PhaseDataWork

@[expose] public section

/-! Caller frames of the three scratch-only physical operations. The
fixed layout uses output n, two3n record buffers and a complete9-word
node arena, all within the reserved128n words. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1PhaseFrames
open DeterministicSpectralRegularisation NLAFastL1PhaseData

theorem generate_frame (n output : ℕ) (s t : MachineState)
    (hMem : ∀ a,a<output+n ∨ output+n+3*n ≤ a → t.memory a=s.memory a)
    (hI : ∀ r,r<114803 ∨ 114812 ≤ r → t.indices r=s.indices r)
    (hR : ∀ r,6 ≤ r → t.registers r=s.registers r) : ScratchFrame n output s t:=by
  refine ⟨?_,?_,fun r hr=>hR r (by omega)⟩
  · intro a ha;exact hMem a (by omega)
  · intro r hr;unfold KeptIndex at hr;exact hI r (by omega)

theorem sort_frame (n output : ℕ) (s t : MachineState)
    (hMem : ∀ a,(a<output+n ∨ output+n+3*n ≤ a) →
      (a<output+4*n ∨ output+4*n+3*n ≤ a) → t.memory a=s.memory a)
    (hI : ∀ r,r<114320 ∨ 114373 ≤ r → t.indices r=s.indices r)
    (hR : ∀ r,6 ≤ r → t.registers r=s.registers r) : ScratchFrame n output s t:=by
  refine ⟨?_,?_,fun r hr=>hR r (by omega)⟩
  · intro a ha;exact hMem a (by omega) (by omega)
  · intro r hr;unfold KeptIndex at hr;exact hI r (by omega)

theorem constructor_frame (n output D : ℕ) (s t : MachineState) (hPower : 2^D ≤ 2*n)
    (hMem : ∀ a,a<output+7*n ∨ output+7*n+9*(2*2^D-1) ≤ a → t.memory a=s.memory a)
    (hI : ∀ r,NLAFastL1TreeConstructorZero.KeptIndex r → t.indices r=s.indices r)
    (hR : ∀ r,5 ≤ r → t.registers r=s.registers r) : ScratchFrame n output s t:=by
  refine ⟨?_,?_,fun r hr=>hR r (by omega)⟩
  · intro a ha;exact hMem a (by omega)
  · intro r hr
    unfold KeptIndex at hr
    exact hI r (by unfold NLAFastL1TreeConstructorZero.KeptIndex;omega)

theorem sweep_index_frame (s t : MachineState)
    (hI : ∀ r,NLAFastL1SweepAudit.KeptIndex r → t.indices r=s.indices r) :
    ∀ r,KeptIndex r → t.indices r=s.indices r:=by
  intro r hr
  unfold KeptIndex at hr
  exact hI r (by unfold NLAFastL1SweepAudit.KeptIndex;omega)

end NLAFastL1PhaseFrames
end
