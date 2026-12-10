module

public import SpectralRegularisation.Implementation.LocalIterationRootPrecisionProgramWork

@[expose] public section

/-! Stored geometry before the precision counter is executed. No precision,
root list, accuracy, future execution or cost certificate is an input. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationRootGeometry
open DeterministicSpectralRegularisation NLAPolynomialDegree
  NLALocalIterationStoredReference
open NLAFFTClientReferenceCauchyPencilCharpolyValues
open scoped Matrix.Norms.L2Operator

structure Geometry (s : MachineState) : Prop where
  dimension : 2 ≤ order s
  nodes_before : s.indices 15+2*order s ≤ frontier s
  core_before : s.indices 16+2*width s*width s ≤ frontier s
  left_before : s.indices 17+2*width s*order s ≤ frontier s
  right_before : s.indices 18+2*order s*width s ≤ frontier s
  x_before : s.indices 19+2*order s*order s ≤ frontier s
  w_before : s.indices 20+2*order s*order s ≤ frontier s
  b_before : s.indices 21+2*order s*order s ≤ frontier s
  inverse : leftBasis s*rightBasis s=1
  represented : currentMatrix s=rightBasis s*coordinateMatrix s*leftBasis s
  current_norm : ‖currentMatrix s‖ ≤ 2
  reference_norm : ∀ i : Fin (order s),‖lambdaVector (order s) (s.indices 15) s.memory i‖ ≤ 2

theorem from_stored {s : MachineState} (h : StoredReference s) : Geometry s :=
  ⟨h.dimension,h.nodes_before,h.core_before,h.left_before,h.right_before,
    h.x_before,h.w_before,h.b_before,h.inverse,h.represented,h.current_norm,h.reference_norm⟩

theorem Geometry.to_stored {s t : MachineState} (h : Geometry s)
    (h0 : t.indices 0=s.indices 0) (h1 : t.indices 1=s.indices 1)
    (hMeta : ∀ i,15 ≤ i → i ≤ 31 → t.indices i=s.indices i)
    (hm : t.memory=s.memory) (hb : 3*order t+1 ≤ bits t) : StoredReference t := by
  let aligned : MachineState := {t with
    indices:=fun i=>if i=0 ∨ i=1 ∨ (15 ≤ i ∧ i ≤ 31) then s.indices i else t.indices i,
    memory:=s.memory}
  have hi : aligned.indices=t.indices := by
    funext i
    dsimp [aligned]
    split
    · next h =>
        rcases h with rfl|rfl|h
        · exact h0.symm
        · exact h1.symm
        · exact (hMeta i h.1 h.2).symm
    · rfl
  have haligned : aligned=t := by
    cases t
    simp_all only [aligned]
  have hb' : 3*order aligned+1 ≤ bits aligned := by
    simpa only [haligned] using hb
  rw [←haligned]
  exact ⟨h.dimension,hb',h.nodes_before,h.core_before,h.left_before,h.right_before,
    h.x_before,h.w_before,h.b_before,h.inverse,h.represented,h.current_norm,h.reference_norm⟩

def prepared (s : MachineState) : MachineState :=
  {NLANaturalIndexCode.run NLALocalIterationRootPrecisionProgram.assignments {s with pc:=0} with pc:=0}

theorem prepared_order (s : MachineState) : order (prepared s)=order s := rfl

theorem prepared_currentMatrix (s : MachineState) : currentMatrix (prepared s)=currentMatrix s := rfl

theorem prepared_stored (s : MachineState) (h : Geometry s) : StoredReference (prepared s) := by
  have frame (i : ℕ) (hi : i < 98000) (h4500 : i ≠ 4500) :
      (prepared s).indices i=s.indices i :=
    NLALocalIterationRootPrecisionProgram.index_frame {s with pc:=0} i h4500 (Or.inl hi)
  have h0:=frame 0 (by decide) (by decide)
  apply h.to_stored h0 (frame 1 (by decide) (by decide))
    (by intro i hi hj;exact frame i (by omega) (by omega))
    (NLANaturalIndexCode.run_memory _ {s with pc:=0})
  have hb : bits (prepared s)=NLALocalIterationRootPrecisionProgram.requestedBits
      (order s) (s.indices 91010) :=
    (NLALocalIterationRootPrecisionProgram.values {s with pc:=0}).2
  calc
    3*order (prepared s)+1=3*order s+1 := by rw [show order (prepared s)=order s from h0]
    _ ≤ NLALocalIterationRootPrecisionProgram.requestedBits (order s) (s.indices 91010) :=
      NLALocalIterationRootPrecisionProgram.precision_floor _ _ (by have:=h.dimension;omega)
    _ = bits (prepared s) := hb.symm

end NLALocalIterationRootGeometry
end
