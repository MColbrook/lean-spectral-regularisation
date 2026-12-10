module

public import SpectralRegularisation.Implementation.RootSeedPrefixUWTWork

@[expose] public section

/-! The actual U/W/T tables and their certificates survive later fresh
allocations. Every preservation premise is supplied by a checked frame. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedPrefixUWT
open DeterministicSpectralRegularisation NLAMatrixMemoryRefinement
  NLARootSeedPrefixTargetData NLARootSeedTriangularCertificate
open scoped Matrix.Norms.L2Operator

theorem Result.transfer {q R : ℕ} {initial coefficient before after : MachineState}
    (h : Result q R initial coefficient before) (hf : Frame before after)
    (h63 : after.indices 91063=before.indices 91063)
    (h64 : after.indices 91064=before.indices 91064)
    (h65 : after.indices 91065=before.indices 91065) : Result q R initial coefficient after := by
  let n:=initial.indices 0
  have hCount : before.indices 0=n := h.target.dimension.trans h.coefficient_output.count
  have hU : U n after=U n before := by
    unfold U
    rw [h63]
    exact NLARootSeedTriangularViews.readMatrix_prefix_eq n _ (before.indices 31) _ _ h.u_span hf.memory_prefix
  have hW : W n after=W n before := by
    unfold W
    rw [h64]
    exact NLARootSeedTriangularViews.readMatrix_prefix_eq n _ (before.indices 31) _ _ h.w_span hf.memory_prefix
  have hT : T n after=T n before := by
    unfold T
    rw [h65]
    exact NLARootSeedTriangularViews.readMatrix_prefix_eq n _ (before.indices 31) _ _ h.t_span hf.memory_prefix
  have hH : readMatrix after.memory (after.indices 34) n=readMatrix before.memory (before.indices 34) n := by
    rw [hf.indices 34 (by unfold StableIndex;omega)]
    exact NLARootSeedTriangularViews.readMatrix_prefix_eq n _ (before.indices 31) _ _
      (by simpa only [hCount] using h.target.h_end) hf.memory_prefix
  have hNode (j : Fin n) : NLAPolynomialDegree.readComplex after.memory (after.indices 91051) j=
      NLAPolynomialDegree.readComplex before.memory (before.indices 91051) j := by
    rw [hf.indices 91051 (by unfold StableIndex;omega)]
    exact word_prefix n _ _ before.memory after.memory
      (by simpa only [h.coefficient_output.count] using h.target.nodes_end) hf.memory_prefix j.val j.is_lt
  refine ⟨h.toResult.transfer hf,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [h63];exact h.u_span.trans hf.frontier
  · rw [h64];exact h.w_span.trans hf.frontier
  · rw [h65];exact h.t_span.trans hf.frontier
  · rw [hW,hU];exact h.wu
  · rw [hU,hW];exact h.uw
  · rw [hU];exact h.norm_u
  · rw [hW];exact h.norm_w
  · rw [hH,hU,hT,hW];exact h.conjugation
  · rw [hT];exact h.norm_t
  · rw [hT];exact h.upper
  · intro j
    rw [hT,hNode j]
    exact h.diagonal j

end NLARootSeedPrefixUWT
end
