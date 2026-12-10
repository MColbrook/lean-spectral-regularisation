module

public import SpectralRegularisation.Implementation.RootTerminalCoordinateSourcePhaseWork
public import SpectralRegularisation.Implementation.RootTerminalTrialUpdateFrameWork
public import SpectralRegularisation.Implementation.RootTerminalReferenceDataWork
public import SpectralRegularisation.Implementation.RootIndividualAllocatedCoordinatesWork

@[expose] public section

/-! The terminal update preserves the two computed coordinates required by
the one-column normalizer. These equations use the indices of its return
state, including the actual conjugated left coordinate at index 126020. -/
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLiteralFirstSelection NLARootLocalStagePotential
  NLARootTerminalExecution NLARootTerminalPhase NLARootTerminalDirection NLABalancedRecoveryStageSequence
  NLAMatrixMemoryRefinement NLAIndividualMatrixVector NLAIndividualCoordinateAdjustment

structure UpdateFrame (m b : MachineState) : Prop where
  grows : m.indices 31≤b.indices 31
  memory : ∀ j, j<m.indices 31 → b.memory j=m.memory j
  stable : ∀ j : ℕ,90000 ≤ j → (j < 111000 ∨ 112000 ≤ j) → (j < 127201 ∨ 127205 < j) →
    (j < 118000 ∨ 118002 < j) → (j < 124000 ∨ 124200 ≤ j) → b.indices j=m.indices j
  scalars : ∀ j : ℕ,10 ≤ j → b.registers j=m.registers j

theorem physical_coordinates {p : Parameters} {A : CMatrix p.n} {δ : ℝ} {seed : Program}
    {s f m b : MachineState} {i : Fin p.n}
    (h : Result p.n A δ seed p s) (d : Directions p.n s f i) (st : Stored p.n f m)
    (cx : m.indices 110012=f.indices 110012) (cy : m.indices 126020+2*p.n≤m.indices 31)
    (cw : ∀ j : Fin p.n,NLAPolynomialDegree.readComplex m.memory (m.indices 126020) j.val=
        star (NLAPolynomialDegree.readComplex f.memory (f.indices 110013) j.val)) (post : UpdateFrame m b) :
    let X:=matrix p.n s 120002
    let W:=matrix p.n s 120003
    let u:=readVector p.n f.memory (f.indices 110014)
    let v:=readVector p.n f.memory (f.indices 110015)
    b.indices 110012+2*p.n≤b.indices 31 ∧ b.indices 126020+2*p.n≤b.indices 31 ∧
      readVector p.n b.memory (b.indices 110012)=W.mulVec u ∧
      readVector p.n b.memory (b.indices 126020)=(fun j=>star (vecMul v X j)) ∧
      ∀ j : Fin p.n,readVector p.n b.memory (b.indices 110012) j≠0 ∧ readVector p.n b.memory (b.indices 126020) j≠0 := by
  intro X W u v
  have x:=post.stable 110012 (by decide) (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
  have y:=post.stable 126020 (by decide) (Or.inr (by decide)) (Or.inl (by decide)) (Or.inr (by decide)) (Or.inr (by decide))
  have xp:=d.spans 110012 (by decide) (by decide)
  have xpm : m.indices 110012+2*p.n≤m.indices 31:=by rw [cx];exact xp.trans st.grows
  have u1 : readVector p.n b.memory (b.indices 110012)=W.mulVec u:=by
    rw [x,NLAIndividualAllocatedDirectionsState.vector_prefix p.n _ _ _ _ xpm post.memory,cx,
      NLAIndividualAllocatedDirectionsState.vector_prefix p.n _ _ _ _ xp st.old_memory];exact d.coordinates_left
  have v1 : readVector p.n b.memory (b.indices 126020)=(fun j=>star (vecMul v X j)):=by
    rw [y,NLAIndividualAllocatedDirectionsState.vector_prefix p.n _ _ _ _ cy post.memory]
    funext j
    exact (cw j).trans (congrArg star (congrFun d.coordinates_right j))
  refine ⟨by rw [x];exact xpm.trans post.grows,by rw [y];exact cy.trans post.grows,u1,v1,?_⟩
  have mk:=targeted (by have:=p.order;omega : 1≤p.n) _ _ h.reference.inverse.1 h.reference.inverse.2 i
    _ _ d.row_lower d.row_upper d.col_lower d.col_upper
  intro j
  rw [u1,v1]
  dsimp only [u,v,X,W]
  rw [d.left,d.right]
  exact ⟨(mk.2.2.1 j).1,by simpa using (mk.2.2.1 j).2⟩

end NLARootTerminalContinuation
end
