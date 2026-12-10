module

public import SpectralRegularisation.Implementation.RootSeedCharacteristicWorkspaceWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedCharacteristicMachine
open DeterministicSpectralRegularisation
open scoped Matrix.Norms.L2Operator

theorem matrix_post (q R : ℕ) (s b f : MachineState)
    (hL : NLARootSeedBasisMachine.Layout s)
    (hMemory : ∀addr,
      (addr < NLAUniformGramInverseRootSetup.freshBase (s.indices 0) (s.indices 20) (s.indices 24) ∨
        NLAUniformGramInverseRoot.workspaceEnd q R (s.indices 0) (s.indices 20) (s.indices 24) ≤ addr) →
      f.memory addr=b.memory addr)
    (base : ℕ) (hb : base ∈ [s.indices 15,s.indices 16,s.indices 17,s.indices 18,
      s.indices 19,s.indices 20,s.indices 23,s.indices 24]) :
    NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) base f.memory=
      NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) base b.memory :=by
  have hCFresh : s.indices 24+2*(s.indices 0*s.indices 0) ≤
      NLAUniformGramInverseRootSetup.freshBase (s.indices 0) (s.indices 20) (s.indices 24) :=by
    simpa only [NLAUniformGramInverseRootSetup.freshBase,Nat.mul_assoc] using
      (Nat.le_max_right (s.indices 20+2*s.indices 0*s.indices 0)
        (s.indices 24+2*s.indices 0*s.indices 0))
  have hEnd : base+2*(s.indices 0*s.indices 0) ≤
      NLAUniformGramInverseRootSetup.freshBase (s.indices 0) (s.indices 20) (s.indices 24) :=by
    by_cases heq : base=s.indices 24
    · subst base;exact hCFresh
    · have hb' : base ∈ [s.indices 15,s.indices 16,s.indices 17,s.indices 18,
          s.indices 19,s.indices 20,s.indices 23] :=by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hb ⊢
        tauto
      exact (hL.matrix_before_c base hb').trans (by omega)
  exact NLARootSeedInverseMachine.matrix_below _ _ _ b f hEnd
    (fun addr ha => hMemory addr (Or.inl ha))

theorem seed_post {q R : ℕ} {s b f : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (hL : NLARootSeedBasisMachine.Layout s) (h : NLARootSeedBasisMachine.Output q R s b pairs)
    (hABI : ∀k ∈ [0,15,16,17,18,19,20,21,22,23,24], f.indices k=s.indices k)
    (hMemory : ∀addr,
      (addr < NLAUniformGramInverseRootSetup.freshBase (s.indices 0) (s.indices 20) (s.indices 24) ∨
        NLAUniformGramInverseRoot.workspaceEnd q R (s.indices 0) (s.indices 20) (s.indices 24) ≤ addr) →
      f.memory addr=b.memory addr)
    (hIndex : ∀k, 63100 ≤ k → f.indices k=b.indices k)
    (hReal : ∀k, 88 ≤ k → f.registers k=b.registers k) :
    NLARootSeedBasisMachine.Output q R s f pairs :=by
  have hM:=matrix_post q R s b f hL hMemory
  have hCFresh : s.indices 24+2*(s.indices 0*s.indices 0) ≤
      NLAUniformGramInverseRootSetup.freshBase (s.indices 0) (s.indices 20) (s.indices 24) :=by
    simpa only [NLAUniformGramInverseRootSetup.freshBase,Nat.mul_assoc] using
      (Nat.le_max_right (s.indices 20+2*s.indices 0*s.indices 0)
        (s.indices 24+2*s.indices 0*s.indices 0))
  have hYEnd : s.indices 22+2*s.indices 0 ≤
      NLAUniformGramInverseRootSetup.freshBase (s.indices 0) (s.indices 20) (s.indices 24) :=
    hL.vector_before_c.2.trans (by omega)
  have hY:=NLARootSeedBasisMachine.vector_below (s.indices 0) (s.indices 22) _ b f hYEnd
    (fun addr ha => hMemory addr (Or.inl ha))
  constructor
  · exact hABI 0 (by simp)
  · exact hABI 15 (by simp)
  · exact hABI 16 (by simp)
  · exact hABI 17 (by simp)
  · exact hABI 18 (by simp)
  · exact hABI 19 (by simp)
  · exact hABI 20 (by simp)
  · exact hABI 21 (by simp)
  · exact hABI 22 (by simp)
  · exact hABI 23 (by simp)
  · exact hABI 24 (by simp)
  · exact h.pair_count
  · exact (hM _ (by simp)).trans h.hmatrix
  · exact (hM _ (by simp)).trans h.umatrix
  · exact (hM _ (by simp)).trans h.vmatrix
  · exact (hM _ (by simp)).trans h.krylov
  · exact (hM _ (by simp)).trans h.basis
  · exact (hM _ (by simp)).trans h.perturbation
  · rw [hM (s.indices 24) (by simp),hM (s.indices 20) (by simp)]
    exact h.inverse_left
  · rw [hM (s.indices 20) (by simp),hM (s.indices 24) (by simp)]
    exact h.inverse_right
  · exact hY.trans h.last_vector
  · rw [hM (s.indices 16) (by simp)]
    exact h.hessenberg
  · exact h.transform_left_inverse
  · exact h.transform_right_inverse
  · exact h.left_norm
  · exact h.right_norm
  · exact (hM _ (by simp)).trans h.input_preserved
  · exact (hReal 88 (by decide)).trans h.eta
  · intro addr hH hU hV hK hW hX hY hB hC hScratch
    exact (hMemory addr hScratch).trans (h.outside addr hH hU hV hK hW hX hY hB hC hScratch)
  · intro k hk
    exact (hIndex k hk).trans (h.indices k hk)
  · intro k hk
    exact (hReal k (by omega)).trans (h.reals k hk)

end NLARootSeedCharacteristicMachine
end
