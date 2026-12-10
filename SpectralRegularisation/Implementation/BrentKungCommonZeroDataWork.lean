module

public import SpectralRegularisation.Implementation.BrentKungCommonZeroGcdCallWork

@[expose] public section

noncomputable section
namespace NLABrentKungCommonZeroData
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLABrentKungCommonZeroProgram NLABrentKungCommonZeroSetup

structure Cache (power NF e fbase dbase B : ℕ) (s : MachineState) : Prop
    extends Inputs NF e fbase dbase B s where
  divisor_count : s.indices 28102=e+1
  gcd_arena : s.indices 28104=gcdArena power NF e B

theorem cache_of_frame (power NF e fbase dbase B : ℕ) (s t : MachineState)
    (h : Cache power NF e fbase dbase B s)
    (hFrame : ∀ i,28000 ≤ i → i ≤ 28104 → t.indices i=s.indices i) :
    Cache power NF e fbase dbase B t := by
  exact ⟨inputs_of_frame _ _ _ _ _ s t h.toInputs (fun i hi hu=>hFrame i hi (by omega)),
    (hFrame _ (by decide) (by decide)).trans h.divisor_count,
    (hFrame _ (by decide) (by decide)).trans h.gcd_arena⟩

theorem reduction_cache (power NF e fbase dbase B : ℕ) (s : MachineState)
    (h : Inputs NF e fbase dbase B s) :
    Cache power NF e fbase dbase B (prepared power 0 1 (reductionAssignments power) s) := by
  obtain ⟨hN,hCount,hF,hD,hArena,hCapacity,hOutput,hCount',hGcd⟩:=
    reduction_values power NF e fbase dbase B {s with pc:=0}
      ⟨h.numerator_count,h.numerator,h.degree,h.divisor,h.arena⟩
  refine ⟨inputs_of_frame _ _ _ _ _ s _ h ?_,hCount',hGcd⟩
  intro i hi hu
  exact prepared_index _ _ _ i _ s (by simp [reductionAssignments,destination];omega)

theorem gcd_values (power NF e fbase dbase B : ℕ) (s : MachineState)
    (h : Cache power NF e fbase dbase B s) :
    (run gcdAssignments s).indices 2000=e+1 ∧ (run gcdAssignments s).indices 2001=e ∧
    (run gcdAssignments s).indices 2002=dbase ∧ (run gcdAssignments s).indices 2003=B ∧
    (run gcdAssignments s).indices 2004=gcdArena power NF e B := by
  simp [gcdAssignments,run,applyAssignment,value,destination,
    h.divisor_count,h.degree,h.divisor,h.arena,h.gcd_arena]

theorem gcd_cache (power NF e fbase dbase B : ℕ) (s : MachineState)
    (h : Cache power NF e fbase dbase B s) :
    Cache power NF e fbase dbase B (prepared power 2 3 gcdAssignments s) := by
  exact cache_of_frame _ _ _ _ _ _ s _ h (fun i hi hu=>prepared_index _ _ _ _ _ _
    (by simp [gcdAssignments,destination];omega))

end NLABrentKungCommonZeroData
end
