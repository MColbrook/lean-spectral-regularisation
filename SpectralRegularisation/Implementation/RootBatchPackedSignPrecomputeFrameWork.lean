module

public import SpectralRegularisation.Implementation.RootBatchPackedSignPrecomputeWork

@[expose] public section

/-! The table builder uses only its private scratch bank. Existing query
descriptors and the other phase words are preserved by its execution. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 9000
namespace NLARootBatch.Packed.Prepare
open DeterministicSpectralRegularisation

def writtenWithin (d : Option ℕ) : Bool := match d with
  | none => true
  | some i => decide (131040 ≤ i ∧ i<131064)

theorem private_indices : prepare.all (fun I=>writtenWithin I.indexDestination)=true := by decide
def realWithin (d : Option ℕ) : Bool := match d with
  | none => true
  | some i => decide (i=0 ∨ (131040 ≤ i ∧ i<131064))

theorem private_registers : prepare.all (fun I=>realWithin (NLARealRegisterFrames.registerDestination I))=true := by decide

theorem protected_words {t : ℕ} {a f : MachineState} (run : execute prepare t a=some f) (i : ℕ)
    (nonzero : 0 < i) (out : i<131040 ∨ 131064 ≤ i) : f.indices i=a.indices i ∧ f.registers i=a.registers i := by
  constructor
  · apply execute_keeps_index prepare i t a f _ run
    apply List.all_eq_true.mpr
    intro I hm
    have ip:=(List.all_eq_true.mp private_indices) I hm
    apply decide_eq_true
    cases hi : I.indexDestination with
    | none => simp [hi]
    | some k =>
      have bound : 131040 ≤ k ∧ k<131064:=by simpa only [hi,writtenWithin,decide_eq_true_eq] using ip
      simp only [hi,ne_eq,Option.some.injEq];omega
  · apply NLARealRegisterFrames.execute_keeps_real prepare i t a f _ run
    apply List.all_eq_true.mpr
    intro I hm
    have ip:=(List.all_eq_true.mp private_registers) I hm
    apply decide_eq_true
    cases hi : NLARealRegisterFrames.registerDestination I with
    | none => simp [hi]
    | some k =>
      have bound : k=0 ∨ (131040 ≤ k ∧ k<131064):=by simpa only [hi,realWithin,decide_eq_true_eq] using ip
      simp only [hi,ne_eq,Option.some.injEq];omega

end NLARootBatch.Packed.Prepare
end
