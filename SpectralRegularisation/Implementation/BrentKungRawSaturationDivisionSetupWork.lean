module

public import SpectralRegularisation.Implementation.BrentKungRawSaturationFinalizationWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawSaturationDivisionSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLABrentKungRawSaturationProgram NLABrentKungRawSaturationSetup NLABrentKungRawSaturationData

def prefixClock (power NW NV d : ℕ) : ℝ :=
  (powerAssignments.length+1 : ℕ)+(NLABrentKungRawPowerRuntime.rawClock (2^power) NW NV d : ℝ)+1+
    (gcdAssignments.length+1 : ℕ)+NLABrentKungInverseRepresentativeCost.gcdClock power d+1

def quotientClock (power NW NV d dg : ℕ) : ℝ :=
  prefixClock power NW NV d+(divisionAssignments.length+1 : ℕ)+
    (NLABrentKungRawSaturationDivisionCall.divisionClock power (d+1) (dg+1) dg : ℝ)+1

theorem division_values (d B dg base frontier : ℕ) (s : MachineState)
    (hCount : s.indices 0=dg+1) (hBase : s.indices 15=base) (hFront : s.indices 18=frontier)
    (hTrueCount : s.indices 27101=d+1) (hMonicBase : s.indices 27102=B) :
    (run divisionAssignments s).indices 1041=d+1 ∧
    (run divisionAssignments s).indices 1045=dg+1 ∧
    (run divisionAssignments s).indices 1040=B ∧
    (run divisionAssignments s).indices 1044=base ∧
    (run divisionAssignments s).indices 1047=frontier ∧
    (run divisionAssignments s).indices 27105=dg+1 ∧
    (run divisionAssignments s).indices 27106=base ∧
    (run divisionAssignments s).indices 27107=frontier := by
  simp [divisionAssignments,run,applyAssignment,value,destination,hCount,hBase,hFront,hTrueCount,hMonicBase]

theorem division_cache (power NW NV wbase vbase B d pb arena : ℕ) (s : MachineState)
    (h : Cache NW NV wbase vbase B d pb arena s) :
    Cache NW NV wbase vbase B d pb arena (prepared power 4 5 divisionAssignments s) := by
  exact cache_of_frame _ _ _ _ _ _ _ _ s _ h (fun i hi hu=>prepared_index _ _ _ _ _ _
    (by simp [divisionAssignments,destination];omega))

end NLABrentKungRawSaturationDivisionSetup
end
