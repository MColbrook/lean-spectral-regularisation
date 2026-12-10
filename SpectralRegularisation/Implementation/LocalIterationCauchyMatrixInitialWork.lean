module

public import SpectralRegularisation.Implementation.LocalIterationCauchyMatrixCacheWork

@[expose] public section

/-! Shared final-register equations build the actual outer-loop cache
without expanding the closed setup interpreter into each field proof.
The finite SSA certificate is kernel evaluated, with no native trust. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCauchyMatrixInitial
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLALocalIterationCauchyWeightsData NLALocalIterationCauchyMatrixData
  NLALocalIterationCauchyMatrixProgram NLALocalIterationCauchyMatrixCache

theorem initial_cache (initial : MachineState) :
    Cache initial 0 0 0 (run initialAssignments initial) := by
  let ready:=run initialAssignments initial
  let n:=order initial
  let r:=rightRank initial
  let s:=leftRank initial
  let m:=queries initial
  let B:=frontier initial
  have hN : ready.indices 112600=n:=
    initial_copy initial 112600 0 (by simp [initialAssignments]) (by decide)
  have hR : ready.indices 112601=r:=
    initial_copy initial 112601 1 (by simp [initialAssignments]) (by decide)
  have hS : ready.indices 112602=s:=
    initial_copy initial 112602 2 (by simp [initialAssignments]) (by decide)
  have hM : ready.indices 112603=m:=
    initial_copy initial 112603 19 (by simp [initialAssignments]) (by decide)
  have hP : ready.indices 112604=initial.indices 15:=
    initial_copy initial 112604 15 (by simp [initialAssignments]) (by decide)
  have hQ : ready.indices 112605=rightSource initial:=
    initial_copy initial 112605 16 (by simp [initialAssignments]) (by decide)
  have hL : ready.indices 112606=leftSource initial:=
    initial_copy initial 112606 17 (by simp [initialAssignments]) (by decide)
  have hQuery : ready.indices 112607=initial.indices 18:=
    initial_copy initial 112607 18 (by simp [initialAssignments]) (by decide)
  have hB : ready.indices 112880=B:=
    initial_copy initial 112880 31 (by simp [initialAssignments]) (by decide)
  have hZero : ready.indices 112890=0:=initial_zero initial
  have hOne : ready.indices 112891=1:=
    initial_equations initial (.literal 112891 1) (by simp [initialAssignments])
  have hTwo : ready.indices 112892=2:=
    initial_equations initial (.literal 112892 2) (by simp [initialAssignments])
  have hMR : ready.indices 112881=m*r := by
    have h:=initial_equations initial (.mul 112881 112603 112601) (by simp [initialAssignments])
    change ready.indices 112881=ready.indices 112603*ready.indices 112601 at h
    rwa [hM,hR] at h
  have hMRS : ready.indices 112884=m*r*s := by
    have h:=initial_equations initial (.mul 112884 112881 112602) (by simp [initialAssignments])
    change ready.indices 112884=ready.indices 112881*ready.indices 112602 at h
    rwa [hMR,hS] at h
  have hTwice : ready.indices 112889=2*m*r*s := by
    have h:=initial_equations initial (.mul 112889 112884 112892) (by simp [initialAssignments])
    change ready.indices 112889=ready.indices 112884*ready.indices 112892 at h
    rw [hMRS,hTwo] at h
    exact h.trans (by ring)
  have hFour : ready.indices 112893=4*m*r*s := by
    have h:=initial_equations initial (.mul 112893 112889 112892) (by simp [initialAssignments])
    change ready.indices 112893=ready.indices 112889*ready.indices 112892 at h
    rw [hTwice,hTwo] at h
    exact h.trans (by ring)
  have hDerivative : ready.indices 112882=derivativeBase n r s m B := by
    have h:=initial_equations initial (.add 112882 112880 112889) (by simp [initialAssignments])
    change ready.indices 112882=ready.indices 112880+ready.indices 112889 at h
    rwa [hB,hTwice] at h
  have hScratch : ready.indices 112608=scratchBase n r s m B := by
    have h:=initial_equations initial (.add 112608 112880 112893) (by simp [initialAssignments])
    change ready.indices 112608=ready.indices 112880+ready.indices 112893 at h
    rwa [hB,hFour] at h
  have hValue : ready.indices 112609=B := by
    have h:=initial_equations initial (.add 112609 112880 112890) (by simp [initialAssignments])
    change ready.indices 112609=ready.indices 112880+ready.indices 112890 at h
    rwa [hB,hZero,Nat.add_zero] at h
  have hDerivativeTarget : ready.indices 112610=derivativeBase n r s m B := by
    have h:=initial_equations initial (.add 112610 112882 112890) (by simp [initialAssignments])
    change ready.indices 112610=ready.indices 112882+ready.indices 112890 at h
    rwa [hDerivative,hZero,Nat.add_zero] at h
  have hA : ready.indices 112611=0:=
    initial_equations initial (.literal 112611 0) (by simp [initialAssignments])
  have hCol : ready.indices 112612=0:=
    initial_equations initial (.literal 112612 0) (by simp [initialAssignments])
  have hStride : ready.indices 112886=2*m := by
    have h:=initial_equations initial (.mul 112886 112603 112892) (by simp [initialAssignments])
    change ready.indices 112886=ready.indices 112603*ready.indices 112892 at h
    rw [hM,hTwo] at h
    exact h.trans (by ring)
  have hRowStride : ready.indices 112887=2*n := by
    have h:=initial_equations initial (.mul 112887 112600 112892) (by simp [initialAssignments])
    change ready.indices 112887=ready.indices 112600*ready.indices 112892 at h
    rw [hN,hTwo] at h
    exact h.trans (by ring)
  have hCompleted : ready.indices 112888=0:=
    initial_equations initial (.literal 112888 0) (by simp [initialAssignments])
  have hEntries : ready.indices 112885=r*s := by
    have h:=initial_equations initial (.mul 112885 112601 112602) (by simp [initialAssignments])
    change ready.indices 112885=ready.indices 112601*ready.indices 112602 at h
    rwa [hR,hS] at h
  have hScratchBase : ready.indices 112883=scratchBase n r s m B := by
    have h:=initial_equations initial (.add 112883 112608 112890) (by simp [initialAssignments])
    change ready.indices 112883=ready.indices 112608+ready.indices 112890 at h
    rwa [hScratch,hZero,Nat.add_zero] at h
  refine ⟨hN,hR,hS,hM,hP,hQ,hL,hQuery,?_,?_,?_,hA,hCol,
    hB,hDerivative,hScratchBase,hEntries,hStride,hRowStride,hCompleted,hZero,hOne,hTwo⟩
  · exact hScratch
  · simpa only [Nat.mul_zero,Nat.add_zero] using hValue
  · simpa only [Nat.mul_zero,Nat.add_zero] using hDerivativeTarget

end NLALocalIterationCauchyMatrixInitial
end

