module

public import SpectralRegularisation.Implementation.RootBatchMomentGatheredDotWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLARealRegisterFrames
def momentIndexPrivate (d : Option ℕ) : Bool := match d with
  | none=>true
  | some k=>decide (k<100000 ∨ 185240≤k)
def momentRealPrivate (d : Option ℕ) : Bool := match d with
  | none=>true
  | some k=>decide (k<100000 ∨ 185325≤k)
theorem moment_index_private : gatheredMomentDot.all (fun I=>momentIndexPrivate I.indexDestination)=true := by decide +kernel
theorem moment_real_private : gatheredMomentDot.all (fun I=>momentRealPrivate (registerDestination I))=true := by decide +kernel
theorem gathered_moment_frames {a f : MachineState} {t : ℕ} (ex : execute gatheredMomentDot t a=some f) :
    (∀ k,100000≤k → k<185240 → f.indices k=a.indices k) ∧
    (∀ k,100000≤k → k<185325 → f.registers k=a.registers k) ∧
    (∀ k,186000≤k → f.indices k=a.indices k ∧ f.registers k=a.registers k) := by
  refine ⟨?_,?_,?_⟩
  · intro k lo hi
    apply execute_keeps_index _ _ _ _ _ _ ex
    apply List.all_eq_true.mpr
    intro I member
    have bound := (List.all_eq_true.mp moment_index_private) I member
    apply decide_eq_true
    cases eq : I.indexDestination with
    | none=>simp [eq]
    | some i=>
      have outside : i<100000 ∨ 185240≤ i := by simpa only [eq,momentIndexPrivate,decide_eq_true_eq] using bound
      simp only [eq,ne_eq,Option.some.injEq];omega
  · intro k lo hi
    apply execute_keeps_real _ _ _ _ _ _ ex
    apply List.all_eq_true.mpr
    intro I member
    have bound := (List.all_eq_true.mp moment_real_private) I member
    apply decide_eq_true
    cases eq : registerDestination I with
    | none=>simp [eq]
    | some i=>
      have outside : i<100000 ∨ 185325≤ i := by simpa only [eq,momentRealPrivate,decide_eq_true_eq] using bound
      simp only [eq,ne_eq,Option.some.injEq];omega
  · intro k hk
    constructor
    · apply execute_keeps_large_indices gatheredMomentDot 185397 t a f _ ex k (by omega)
      unfold programIndexWritesBelow
      decide +kernel
    · apply execute_keeps_large_reals gatheredMomentDot 185385 t a f _ ex k (by omega)
      unfold programRealWritesBelow
      decide +kernel
#print axioms moment_index_private
#print axioms moment_real_private
#print axioms gathered_moment_frames
end NLARootBatch.MomentConstruction
end
