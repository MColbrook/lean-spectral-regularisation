module

public import SpectralRegularisation.Implementation.IndividualComplexRankOneUpdatePersistentWork

@[expose] public section

/-! Honest transport of the existing kernel frames into the saved caller
state. These are internal consequences of actual stage executions. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualComplexRankOneUpdateState
open DeterministicSpectralRegularisation NLAIndividualComplexRankOneUpdateCode

theorem Persistent.output {q R : ℕ} {initial current final : MachineState}
    (h : Persistent q R initial current) (output ending : ℕ)
    (hL : initial.indices 31 ≤ output)
    (hU : ending ≤ endPointer q R (initial.indices 0) (initial.indices 31))
    (hP : ∀ i,StableIndex i → final.indices i=current.indices i)
    (hI : ∀ i,90000 ≤ i → (i < 111000 ∨ 112000 ≤ i) → ¬SharedIndex i → final.indices i=current.indices i)
    (hM : ∀ a,a < output ∨ ending ≤ a → final.memory a=current.memory a)
    (hR : ∀ r,10 ≤ r → final.registers r=current.registers r) :
    Persistent q R initial final := by
  apply h.transfer hP hI ?_ hR
  intro a ha
  exact hM a (by rcases ha with ha|ha;exact Or.inl (by omega);exact Or.inr (by omega))

theorem Persistent.large_output {q R : ℕ} {initial current final : MachineState}
    (h : Persistent q R initial current) (output ending natBound realBound : ℕ)
    (hL : initial.indices 31 ≤ output)
    (hU : ending ≤ endPointer q R (initial.indices 0) (initial.indices 31))
    (hNat : natBound ≤ 90000) (hReal : realBound ≤ 10)
    (hI : ∀ i,natBound ≤ i → final.indices i=current.indices i)
    (hM : ∀ a,a < output ∨ ending ≤ a → final.memory a=current.memory a)
    (hR : ∀ r,realBound ≤ r → final.registers r=current.registers r) :
    Persistent q R initial final := by
  apply h.output output ending hL hU ?_ ?_ hM ?_
  · intro i hi
    have hb:=stable_bounds i hi
    exact hI i (by omega)
  · intro i hi ho hs
    exact hI i (by omega)
  · intro r hr
    exact hR r (by omega)

theorem Persistent.outer_output {q R : ℕ} {initial current final : MachineState}
    (h : Persistent q R initial current) (output ending : ℕ)
    (hL : initial.indices 31 ≤ output)
    (hU : ending ≤ endPointer q R (initial.indices 0) (initial.indices 31))
    (hI : ∀ i,1630 ≤ i → (i < 106200 ∨ 106300 ≤ i) → final.indices i=current.indices i)
    (hM : ∀ a,a < output ∨ ending ≤ a → final.memory a=current.memory a)
    (hR : ∀ r,9 ≤ r → final.registers r=current.registers r) :
    Persistent q R initial final := by
  apply h.output output ending hL hU ?_ ?_ hM ?_
  · intro i hi
    have hb:=stable_bounds i hi
    exact hI i (by omega) (Or.inr (by omega))
  · intro i hi ho hs
    have hRegion : i < 106200 ∨ 106300 ≤ i := by unfold SharedIndex at hs;omega
    exact hI i (by omega) hRegion
  · intro r hr
    exact hR r (by omega)

theorem Persistent.binary_output {q R : ℕ} {initial current final : MachineState}
    (h : Persistent q R initial current) (output ending : ℕ)
    (hL : initial.indices 31 ≤ output)
    (hU : ending ≤ endPointer q R (initial.indices 0) (initial.indices 31))
    (hI : ∀ i,42010 ≤ i → (i < 112200 ∨ 112300 ≤ i) → final.indices i=current.indices i)
    (hM : ∀ a,a < output ∨ ending ≤ a → final.memory a=current.memory a)
    (hR : ∀ r,8 ≤ r → final.registers r=current.registers r) :
    Persistent q R initial final := by
  apply h.output output ending hL hU ?_ ?_ hM ?_
  · intro i hi
    have hb:=stable_bounds i hi
    exact hI i (by omega) (Or.inl (by omega))
  · intro i hi ho hs
    have hRegion : i < 112200 ∨ 112300 ≤ i := by unfold SharedIndex at hs;omega
    exact hI i (by omega) hRegion
  · intro r hr
    exact hR r (by omega)

theorem Persistent.scalar {q R : ℕ} {initial current : MachineState}
    (h : Persistent q R initial current) : Persistent q R initial (scalarState current) :=
  h.transfer (fun _ _=>rfl) (fun _ _ _ _=>rfl) (fun _ _=>rfl) (scalar_frame current).2.2

end NLAIndividualComplexRankOneUpdateState
end
