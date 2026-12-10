module

public import SpectralRegularisation.Implementation.RootBatchWeightedOutputRowWork
public import SpectralRegularisation.Implementation.RootBatchFourPackedComponentsWork
public import SpectralRegularisation.Implementation.RootBatchTriangularErrorWork
public import SpectralRegularisation.Implementation.RootBatchActualGroupSweepWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation

/-- The four component words consumed by the assembly loop lie in the four
component arrays just produced, strictly below the new output frontier. -/
theorem component_word_addresses {a c : MachineState} {N b rows w : ℕ} (d : GroupPrecision a N b rows w)
    (fr : GroupFrame a c) (top : c.indices 31=a.indices 31+4*(w+rows)) (i : ℕ) (hi : i<rows) :
    (∀ k : Fin 4,farProductAddr (rowSnapshot c i) k.val=a.indices 31+k.val*(w+rows)+w+i) ∧
    ∀ k : Fin 4,farProductAddr (rowSnapshot c i) k.val<c.indices 31 := by
  have wv : c.indices 132700=w := (fr.ix _ (by decide)).trans d.count
  have hv : c.indices 132701=rows := (fr.ix _ (by decide)).trans d.height
  have addr (k : Fin 4) : farProductAddr (rowSnapshot c i) k.val=a.indices 31+k.val*(w+rows)+w+i := by
    simp [farProductAddr,farRowBase,rowSnapshot,wv,hv,top,Nat.add_sub_cancel] <;> omega
  refine ⟨addr,?_⟩;intro k
  have le : k.val*(w+rows)+(w+rows)≤4*(w+rows):=by
    rw [←Nat.succ_mul];exact Nat.mul_le_mul_right _ k.isLt
  rw [addr,top];omega

/-- Recombine the actual four packed outputs with sign and order matching
ordinary complex multiplication. -/
theorem packed_number_error {a c : MachineState} {N b rows w : ℕ} (mat : Bool→ℕ→ℕ→ℝ)
    (d : GroupPrecision a N b rows w) (fr : GroupFrame a c)
    (top : c.indices 31=a.indices 31+4*(w+rows))
    (words : ∀ (k : Fin 4) (i : ℕ),i<rows →
      |c.memory (a.indices 31+k.val*(w+rows)+w+i)-componentValue a w mat i k|≤rowTolerance N b)
    (i : ℕ) (hi : i<rows) :
    ‖packedNumber (rowSnapshot c i)-trueComplexProduct a w mat i‖≤4*rowTolerance N b := by
  obtain ⟨addr,_⟩:=component_word_addresses d fr top i hi
  let s:=rowSnapshot c i
  have cap (k : Fin 4) : |s.memory (farProductAddr s k.val)-componentValue a w mat i k|≤rowTolerance N b := by
    change |c.memory (farProductAddr (rowSnapshot c i) k.val)-_|≤_;rw [addr];exact words k i hi
  have err:=complex_product_error (z:=packedNumber s) rfl rfl (cap 0) (cap 1) (cap 2) (cap 3)
  rw [←components_eq_complex,←sub_sub];exact err
end NLARootBatch.Packed
end
