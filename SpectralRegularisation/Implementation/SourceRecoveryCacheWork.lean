module

public import SpectralRegularisation.Implementation.SourceRecoveryAllocationWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceRecoveryCache
open DeterministicSpectralRegularisation NLANaturalIndexCode NLASourceRecoveryLayout

theorem cache_transfer (n w y u v anchor : ℕ) {s t : MachineState}
    (h : Caches n w y u v anchor s)
    (hOld : ∀ i, 8000 ≤ i → i ≤ 8050 → t.indices i=s.indices i)
    (hNew : ∀ i, 9200 ≤ i → i ≤ 9210 → t.indices i=s.indices i) : Caches n w y u v anchor t := by
  exact ⟨old_cache_transfer _ _ _ _ _ _ h.toCaches hOld,
    (hNew 9201 (by decide) (by decide)).trans h.wide_words,
    (hNew 9200 (by decide) (by decide)).trans h.raw_stop,
    (hNew 9202 (by decide) (by decide)).trans h.left_eq,
    (hNew 9203 (by decide) (by decide)).trans h.right_eq,
    (hNew 9204 (by decide) (by decide)).trans h.negative_left,
    (hNew 9205 (by decide) (by decide)).trans h.saved_adjoint_u,
    (hNew 9206 (by decide) (by decide)).trans h.negative_v_eq,
    (hNew 9207 (by decide) (by decide)).trans h.zero_table,
    (hNew 9208 (by decide) (by decide)).trans h.padded_stack,
    (hNew 9209 (by decide) (by decide)).trans h.padded_left,
    (hNew 9210 (by decide) (by decide)).trans h.padded_right⟩

theorem cache_transfer_high (n w y u v anchor : ℕ) {s t : MachineState}
    (h : Caches n w y u v anchor s) (hi : ∀ i, 8000 ≤ i → t.indices i=s.indices i) :
    Caches n w y u v anchor t :=
  cache_transfer _ _ _ _ _ _ h (by intro i hlo hhi;exact hi i hlo) (by intro i hlo hhi;exact hi i (by omega))

theorem cache_transfer_factors (n w y u v anchor : ℕ) {s t : MachineState}
    (h : Caches n w y u v anchor s)
    (hi : ∀ i, 8000 ≤ i → (i<9010 ∨ 9014 ≤ i) → t.indices i=s.indices i) :
    Caches n w y u v anchor t :=
  cache_transfer _ _ _ _ _ _ h
    (by intro i hlo hhi;exact hi i hlo (Or.inl (by omega)))
    (by intro i hlo hhi;exact hi i (by omega) (Or.inr (by omega)))

theorem reset_cache (n w y u v anchor : ℕ) (s : MachineState)
    (h : Caches n w y u v anchor s) : Caches n w y u v anchor {s with pc:=0} :=
  cache_transfer_high _ _ _ _ _ _ h (by intro i hi;rfl)

def factorArguments : List Assignment := [
  .add 9000 8000 8010,.add 9001 8027 8010,.add 9002 8005 8010,
  .add 9003 8023 8010,.add 9004 8024 8010,.add 9005 9202 8010,
  .add 9006 9203 8010,.add 9007 9204 8010]

theorem factor_arguments_cache (n w y u v anchor : ℕ) (s : MachineState)
    (h : Caches n w y u v anchor s) : Caches n w y u v anchor (run factorArguments s) := by
  apply cache_transfer _ _ _ _ _ _ h
  · intro i hlo hhi
    apply run_index_outside
    simp [factorArguments,destination]
    omega
  · intro i hlo hhi
    apply run_index_outside
    simp [factorArguments,destination]
    omega

theorem factor_arguments_inputs (n w y u v anchor : ℕ) (s : MachineState)
    (h : Caches n w y u v anchor s) :
    NLASourceInverseFactorProgram.Inputs n (w+w) anchor
      (NLASourceGramLayout.generatorLeft n w y u v anchor) (NLASourceGramLayout.generatorRight n w y u v anchor)
      (leftProduct n w y u v anchor) (rightProduct n w y u v anchor) (negativeLeft n w y u v anchor)
      (run factorArguments s) := by
  constructor <;> simp [factorArguments,run,applyAssignment,value,destination,
    h.order,h.doubled_width,h.anchor_eq,h.generator_left,h.generator_right,h.left_eq,h.right_eq,h.negative_left,h.zero]

theorem factor_arguments_frame (s : MachineState) (i : ℕ) (hi : 9300 ≤ i) :
    (run factorArguments s).indices i=s.indices i := by
  apply run_index_outside
  simp [factorArguments,destination]
  omega

end NLASourceRecoveryCache
