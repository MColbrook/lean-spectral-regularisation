module

public import SpectralRegularisation.Implementation.RootTerminalSourceDirectionsWork
public import SpectralRegularisation.Implementation.RootFirstIndividualPencilMeaningWork
public import SpectralRegularisation.Implementation.RootFirstIndividualPencilExecutionWork

@[expose] public section

/-! The first terminal pencil uses the same ordinary-row coefficient program as
the individual pencil. This transport identifies its actual input arrays with
the adjusted terminal directions and the original selected reference. -/
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalExecution
open DeterministicSpectralRegularisation NLARootLiteralFirstSelection
  NLARootLocalStagePotential NLARootFirstIndividualPencil NLAMatrixMemoryRefinement

theorem old_matrix {n : ℕ} {s f : MachineState} {i : Fin n} (d : Directions n s f i)
    (slot : ℕ) (ptr : f.indices slot=s.indices slot)
    (span : s.indices slot+2*(n*n)≤s.indices 31) :
    matrix n f slot=matrix n s slot := by
  unfold matrix
  rw [ptr]
  exact NLAIndividualAllocatedDirectionsState.matrix_prefix n _ _ _ _ span d.original

theorem old_nodes {n : ℕ} {s f : MachineState} {i : Fin n} (d : Directions n s f i)
    (span : s.indices 120004+2*n≤s.indices 31) : nodes n f=nodes n s := by
  funext j
  unfold nodes
  rw [d.current_nodes]
  apply Complex.ext
  · exact d.original _ (by have:=j.isLt; omega)
  · exact d.original _ (by have:=j.isLt; omega)

theorem current_reference {n : ℕ} {A : CMatrix n} {δ : ℝ} {p : Parameters}
    {s f : MachineState} {i : Fin n} (r : Reference n A δ p s) (d : Directions n s f i) :
    Reference n A δ p f := by
  apply r.transfer _ d.grows d.original
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl
  · exact d.dimension.trans r.dimension.symm
  · exact d.current_B
  · exact d.current_X
  · exact d.current_W
  · exact d.current_nodes

theorem physical_charpoly {n : ℕ} {A : CMatrix n} {δ : ℝ} {p : Parameters}
    {s f g : MachineState} {i : Fin n} (r : Reference n A δ p s) (d : Directions n s f i)
    (hc : Conjugated n f g) (t : ℂ) :
    (B n f+t • F n f).charpoly=(inputMatrix n f g+t • inputOuter n f g).charpoly := by
  rw [inputMatrix_eq hc (current_reference r d).nodes_span,
    inputOuter_eq hc (d.spans _ (by decide) (by decide)) (d.spans _ (by decide) (by decide)),
    old_nodes d r.nodes_span,d.coordinates_left,d.coordinates_right]
  unfold B F
  rw [old_matrix d _ d.current_B r.b_span,r.diagonalization]
  exact ordinary_rankone_charpoly _ _ _ _ _ r.inverse.1 r.inverse.2 t

theorem physical_polynomials {n : ℕ} {A : CMatrix n} {δ : ℝ} {p : Parameters}
    {s f g : MachineState} {i : Fin n} (r : Reference n A δ p s) (d : Directions n s f i)
    (hc : Conjugated n f g) :
    (inputMatrix n f g).charpoly=P n f ∧ (inputMatrix n f g+inputOuter n f g).charpoly=
      (B n f+F n f).charpoly := by
  constructor
  · simpa only [zero_smul,add_zero,P] using (physical_charpoly r d hc 0).symm
  · simpa only [one_smul] using (physical_charpoly r d hc 1).symm

end NLARootTerminalExecution
end
