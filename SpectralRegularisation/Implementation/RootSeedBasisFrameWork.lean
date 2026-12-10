module

public import SpectralRegularisation.Implementation.RootSeedBasisFinalWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedBasisMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode

theorem chain_outside (inverseProgram : Program) {q R : ℕ} {s i j l r : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (hD : ChainData q R s i j l r pairs) :
    ∀addr,
      (addr < s.indices 16 ∨ s.indices 16+2*(s.indices 0*s.indices 0) ≤ addr) →
      (addr < s.indices 17 ∨ s.indices 17+2*(s.indices 0*s.indices 0) ≤ addr) →
      (addr < s.indices 18 ∨ s.indices 18+2*(s.indices 0*s.indices 0) ≤ addr) →
      (addr < s.indices 19 ∨ s.indices 19+2*(s.indices 0*s.indices 0) ≤ addr) →
      (addr < s.indices 20 ∨ s.indices 20+2*(s.indices 0*s.indices 0) ≤ addr) →
      (addr < s.indices 21 ∨ s.indices 21+2*s.indices 0 ≤ addr) →
      (addr < s.indices 22 ∨ s.indices 22+2*s.indices 0 ≤ addr) →
      (addr < s.indices 23 ∨ s.indices 23+2*(s.indices 0*s.indices 0) ≤ addr) →
      (addr < s.indices 24 ∨ s.indices 24+2*(s.indices 0*s.indices 0) ≤ addr) →
      (addr < NLAUniformGramInverseRootSetup.freshBase (s.indices 0) (s.indices 20) (s.indices 24) ∨
        NLAUniformGramInverseRoot.workspaceEnd q R (s.indices 0) (s.indices 20) (s.indices 24) ≤ addr) →
      (finalState inverseProgram s r).memory addr=s.memory addr :=by
  intro addr hH hU hV hK hW hX hY hB hC hScratch
  exact (congrFun (final_fields inverseProgram s r).1 addr).trans
    ((hD.outside_inverse addr hC hScratch).trans
      ((hD.vector_frame addr hY).trans
        ((hD.conjugated.outside addr hW hB).trans
          ((hD.initialized.outside addr hH hU hV hK hW hX hY).trans
            (congrFun (run_memory captureAssignments s) addr)))))

theorem chain_input (inverseProgram : Program) {q R : ℕ} {s i j l r : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (hL : Layout s) (hD : ChainData q R s i j l r pairs) :
    NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 15)
      (finalState inverseProgram s r).memory=NLARootSeedInitializedMachine.inputMatrix s :=by
  have hAH:=hL.ah
  have hHU:=hL.hu
  have hUV:=hL.uv
  have hVK:=hL.vk
  have hKW:=hL.kw
  have hWX:=hL.wx
  have hXY:=hL.xy
  have hYB:=hL.yb
  have hBC:=hL.bc
  have hFresh : s.indices 24+2*s.indices 0*s.indices 0 ≤
      NLAUniformGramInverseRootSetup.freshBase (s.indices 0) (s.indices 20) (s.indices 24) :=
    Nat.le_max_right _ _
  have hLeft : ∀addr, addr < s.indices 16 →
      (finalState inverseProgram s r).memory addr=s.memory addr :=by
    intro addr ha
    exact chain_outside inverseProgram hD addr (Or.inl ha)
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  ext row col
  have hj : row.val*s.indices 0+col.val < s.indices 0*s.indices 0 :=by
    simpa only [Nat.mul_comm] using
      NLARootSeedKrylovMachine.flat_index_lt (s.indices 0) row.val col.val row.isLt col.isLt
  have h0 : s.indices 15+2*(row.val*s.indices 0+col.val) < s.indices 16 :=by omega
  have h1 : s.indices 15+2*(row.val*s.indices 0+col.val)+1 < s.indices 16 :=by omega
  simp only [NLARootSeedInitializedMachine.inputMatrix,NLARootSeedKrylovWordBridge.matrixWords,
    NLAMonicDivisionMachine.readComplex,hLeft _ h0,hLeft _ h1]

end NLARootSeedBasisMachine
end
