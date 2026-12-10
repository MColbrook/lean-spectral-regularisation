module


public import SpectralRegularisation.Implementation.RootAssemblyParentDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridOrigin
open Matrix DeterministicSpectralRegularisation NLARootLiteralFirstSelection NLARootLocalStagePotential
 NLARootAssemblyFirstStop
open scoped Matrix.Norms.L2Operator

/-- Distances and threshold used by the assembly theorem are recovered from
the measured nearest-gap and squared-score words of the original selector. -/
theorem measured_cut {n m : ℕ} {A : CMatrix n} {δ : ℝ} {seed : Program} {p : Parameters} {s : MachineState}
    (res : NLARootLiteralFirstSelection.Result n A δ seed p s) (hn : 2≤n) (e : Fin m ↪ Fin n)
    (eligible : ∀ i,scoreWord s (e i)≤(s.registers 114001)^2) :
    let Q:=max 1 (s.registers 114001)
    let σ:=fun i:Fin m=>Real.sqrt (gapWord s (e i))
    let v:=nodes n s ∘ e
    1≤Q ∧ (∀ i,σ i=NLASpectralBounds.nearestGap (nodes n s) (e i)) ∧
    (∀ i,‖v i‖≤2) ∧ (∀ i,0≤σ i) ∧ (∀ i,σ i≤4) ∧
    (∀ i j,i≠j → σ i≤dist (v i) (v j)) ∧ ∀ i,1≤Q*σ i := by
  intro Q σ v
  have info (i:Fin m):=retained_cutoff res hn (e i) (eligible i)
  refine ⟨le_max_left _ _,?_,?_,fun i=>(info i).1.le,fun i=>(info i).2.1,?_,?_⟩
  · intro i
    have pos:=(NLASpectralBounds.nearestGap_positive_attained_minimum (nodes n s)
      res.reference.injective (e i) (NLASpectralBounds.fin_has_other_index hn (e i))).1
    change Real.sqrt (gapWord s (e i))=_
    rw [(stored_score_identity res hn (e i)).1,Real.sqrt_sq pos.le]
  · intro i
    exact res.reference.node_norm (e i)
  · intro i j ne
    exact (info i).2.2.1 (e j) (fun eq=>ne (e.injective eq))
  · intro i
    exact (info i).2.2.2.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (info i).1.le)

end NLARootAssemblyGridOrigin
end
