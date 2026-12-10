module

public import SpectralRegularisation.Implementation.LocalIterationMixedMomentCacheWork

@[expose] public section

/-! Actual initial SSA setters construct every immutable cache value.
The full original low metadata and precision words are read before use. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationMixedMomentInitial
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLALocalIterationMixedMomentProgram NLALocalIterationMixedMomentExecutionData
open NLALocalIterationMixedMomentCache

theorem initial_cache (initial : MachineState) : Cache initial 0 (run initialAssignments initial) := by
  let ready:=run initialAssignments initial
  let n:=initial.indices 0
  let m:=initial.indices 1
  let B:=initial.indices 31
  have hN : ready.indices 116000=n:=initial_copy initial _ _ (by simp [initialAssignments]) (by decide)
  have hM : ready.indices 116001=m:=initial_copy initial _ _ (by simp [initialAssignments]) (by decide)
  have hC : ready.indices 116010=initial.indices 15:=initial_copy initial _ _ (by simp [initialAssignments]) (by decide)
  have hG : ready.indices 116011=initial.indices 16:=initial_copy initial _ _ (by simp [initialAssignments]) (by decide)
  have hB : ready.indices 116004=B:=initial_copy initial _ _ (by simp [initialAssignments]) (by decide)
  have hZero : ready.indices 116090=0:=initial_zero initial
  have hOne : ready.indices 116091=1:=initial_equations initial (.literal 116091 1) (by simp [initialAssignments])
  have hTwo : ready.indices 116092=2:=initial_equations initial (.literal 116092 2) (by simp [initialAssignments])
  have hSquare : ready.indices 116093=m*m := by
    have h:=initial_equations initial (.mul 116093 116001 116001) (by simp [initialAssignments])
    change ready.indices 116093=ready.indices 116001*ready.indices 116001 at h
    rwa [hM] at h
  have hTwiceN : ready.indices 116094=2*n := by
    have h:=initial_equations initial (.mul 116094 116000 116092) (by simp [initialAssignments])
    change ready.indices 116094=ready.indices 116000*ready.indices 116092 at h
    rw [hN,hTwo] at h
    exact h.trans (by ring)
  have hTwiceM : ready.indices 116095=2*m := by
    have h:=initial_equations initial (.mul 116095 116001 116092) (by simp [initialAssignments])
    change ready.indices 116095=ready.indices 116001*ready.indices 116092 at h
    rw [hM,hTwo] at h
    exact h.trans (by ring)
  have hQ : ready.indices 116012=conjugateBase n B := by
    have h:=initial_equations initial (.add 116012 116004 116094) (by simp [initialAssignments])
    change ready.indices 116012=ready.indices 116004+ready.indices 116094 at h
    rwa [hB,hTwiceN] at h
  have hP : ready.indices 116013=productBase n m B := by
    have h:=initial_equations initial (.add 116013 116012 116095) (by simp [initialAssignments])
    change ready.indices 116013=ready.indices 116012+ready.indices 116095 at h
    rwa [hQ,hTwiceM] at h
  have hD : ready.indices 116014=pairingBase n m B := by
    have h:=initial_equations initial (.add 116014 116013 116095) (by simp [initialAssignments])
    change ready.indices 116014=ready.indices 116013+ready.indices 116095 at h
    rwa [hP,hTwiceM] at h
  have hE : ready.indices 116015=finalEnd n m B := by
    have h:=initial_equations initial (.add 116015 116014 116092) (by simp [initialAssignments])
    change ready.indices 116015=ready.indices 116014+ready.indices 116092 at h
    rwa [hD,hTwo] at h
  have hCounter : ready.indices 116016=0:=initial_equations initial (.literal 116016 0) (by simp [initialAssignments])
  have hBits : ready.indices 116048=initial.indices 4500:=initial_copy initial _ _ (by simp [initialAssignments]) (by decide)
  refine ⟨hN,hM,hC,hG,hB,hQ,hP,hD,hE,hCounter,hSquare,hZero,hOne,hTwo,hBits,?_⟩
  intro i hlo hhi
  apply initial_copy initial (116030+(i-18)) i
  · interval_cases i <;> simp [initialAssignments]
  · omega

theorem initial_prefix (initial : MachineState) : Prefix initial 0 (run initialAssignments initial) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht
    omega
  · intro a _
    exact congrFun (run_memory initialAssignments initial) a
  · intro i hi ho
    apply run_index_outside
    simp [initialAssignments,destination]
    omega
  · intro i _
    exact congrFun (run_reals initialAssignments initial) i

end NLALocalIterationMixedMomentInitial
end
