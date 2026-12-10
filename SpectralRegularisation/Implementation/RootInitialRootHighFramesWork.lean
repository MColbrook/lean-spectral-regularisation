module

public import SpectralRegularisation.Implementation.RootInitialRootFramesWork

@[expose] public section

/-! Exact high-register transport through precision preparation and the
actual root program. This retains the phase parameters/global caches and
the original tolerance/scalar data; it says nothing about Nat2. -/
noncomputable section
set_option autoImplicit false
namespace NLARootInitialRootHighFrames
open DeterministicSpectralRegularisation NLALocalIterationRootGeometry

attribute [local irreducible] NLANaturalIndexCode.run

theorem prepared_high_index (s : MachineState) (i : ℕ) (hi : 98012 ≤ i) :
    (prepared {s with pc:=0}).indices i=s.indices i := by
  simpa only [prepared] using NLALocalIterationRootPrecisionProgram.index_frame
    {{s with pc:=0} with pc:=0} i (by omega) (Or.inr hi)

theorem high_indices {s out : MachineState}
    (h : NLALocalIterationCharpolyRootExecution.Result (prepared {s with pc:=0}) out)
    (i : ℕ) (hi : 98012 ≤ i) : out.indices i=s.indices i :=
  (h.index_frame i (by omega) (by omega) (Or.inr (by omega)) (Or.inr (by omega))).trans
    (prepared_high_index s i hi)

theorem reals {s out : MachineState}
    (h : NLALocalIterationCharpolyRootExecution.Result (prepared {s with pc:=0}) out)
    (i : ℕ) (hi : 6200 ≤ i) (hne : i≠97089) : out.registers i=s.registers i :=
  (h.real_frame i hi hne).trans (congrFun (NLARootInitialRootFrames.prepared_data s).2 i)

end NLARootInitialRootHighFrames
end
