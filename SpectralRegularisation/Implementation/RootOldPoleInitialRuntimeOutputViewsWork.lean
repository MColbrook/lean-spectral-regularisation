module

public import SpectralRegularisation.Implementation.RootOldPoleInitialRuntimeRootWork

@[expose] public section

/-! Physical source/output views of the actual runtime result. Existing
prefix-word and matrix-prefix proofs and the flat one-column Gram algebra
are attributed reuse; no new execution or mathematical input oracle occurs. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleInitialRuntimeOutputViews
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAMatrixMemoryRefinement
  NLARootOldPoleInitialRuntime NLAVectorProjectionEuclidean Matrix
open scoped BigOperators

theorem node_words {q R : ℕ} {initial final : MachineState} (h : Result q R initial final)
    (hSpan : initial.indices 91081+2*initial.indices 0 ≤ initial.indices 31) (j : Fin (initial.indices 0)) :
    readComplex final.memory (final.indices 15) j=readComplex initial.memory (initial.indices 91081) j := by
  rw [h.nodes_pointer]
  exact NLARootSeedPrefixTargetData.word_prefix _ _ _ initial.memory final.memory hSpan
    (fun a ha=>h.memory a (Or.inl ha)) j.val j.is_lt

theorem basis_words {q R : ℕ} {initial final : MachineState} (h : Result q R initial final)
    (hX : initial.indices 91088+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hY : initial.indices 91089+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31) :
    readMatrix final.memory (final.indices 19) (initial.indices 0)=
      readMatrix initial.memory (initial.indices 91088) (initial.indices 0) ∧
    readMatrix final.memory (final.indices 20) (initial.indices 0)=
      readMatrix initial.memory (initial.indices 91089) (initial.indices 0) := by
  rw [h.right_basis_pointer,h.left_basis_pointer]
  exact ⟨NLASeedEigenvectorDirectMeaning.matrix_prefix _ _ _ initial.memory final.memory hX
      (fun a ha=>h.memory a (Or.inl ha)),
    NLASeedEigenvectorDirectMeaning.matrix_prefix _ _ _ initial.memory final.memory hY
      (fun a ha=>h.memory a (Or.inl ha))⟩

theorem flat_Gram {q R : ℕ} {initial final : MachineState} (h : Result q R initial final) :
    (Matrix.of (fun (i : Fin (initial.indices 0)) (_ : Fin 1)=>flatVector initial final i))ᴴ *
      Matrix.of (fun (i : Fin (initial.indices 0)) (_ : Fin 1)=>flatVector initial final i)=
        Matrix.diagonal (fun _ : Fin 1=>((gram initial final:ℝ):ℂ)) := by
  have hw (i : Fin (initial.indices 0)):flatVector initial final i=((1/final.registers 106150:ℝ):ℂ):=by
    change readComplex final.memory (final.indices 17) (1*i.val)=_
    simpa only [one_mul,Complex.ofReal_div,Complex.ofReal_one] using h.flat_words i
  ext i j
  have hij:i=j:=Subsingleton.elim _ _
  subst j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,hw,←starRingEnd_apply,
    Complex.conj_ofReal,Matrix.diagonal_apply_eq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [h.gram_formula]
  push_cast
  ring

theorem output_spans {q R : ℕ} {initial final : MachineState} (h : Result q R initial final) :
    final.indices 16+2 ≤ final.indices 31 ∧
      final.indices 17+2*initial.indices 0 ≤ final.indices 31 ∧
      final.indices 21+2*(initial.indices 0*initial.indices 0)=final.indices 31 := by
  rw [h.core_pointer,h.right_flat_pointer,h.matrix_pointer,h.frontier]
  unfold newMatrixPointer arenaEnd
  refine ⟨?_,?_,?_⟩
  · omega
  · omega
  · ring

end NLARootOldPoleInitialRuntimeOutputViews
end
