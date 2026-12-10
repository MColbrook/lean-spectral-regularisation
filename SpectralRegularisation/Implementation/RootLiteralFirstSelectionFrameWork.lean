module

public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionCacheWork
public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionScalarWork
public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionReferenceTransportWork

@[expose] public section

/-! Physical frame lemmas for the first-selection composition. These preserve
only explicitly protected scalar words or old source spans. The reviewed
matrix-prefix lemma is reused with attribution, not as a new algorithm. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLiteralFirstSelection
open DeterministicSpectralRegularisation NLAMatrixMemoryRefinement

theorem ScalarFields.transfer {n : ℕ} {delta : ℝ} {old new : MachineState}
    (h : ScalarFields n delta old)
    (hi : ∀ i : ℕ,i∈[0,91010,107700,107710,107800] → new.indices i=old.indices i)
    (hd : new.registers 90000=old.registers 90000) : ScalarFields n delta new :=
  ⟨(hi 0 (by decide)).trans h.dimension,hd.trans h.delta_value,
    (hi 91010 (by decide)).trans h.level,(hi 107700 (by decide)).trans h.m_value,
    (hi 107710 (by decide)).trans h.k_value,(hi 107800 (by decide)).trans h.helper_depth⟩

theorem cache_scalar {n : ℕ} {delta : ℝ} {s : MachineState}
    (h : ScalarFields n delta s) : ScalarFields n delta (cached s) := by
  apply h.transfer _ (congrFun (setters_memory_reals s).2.1 90000)
  intro i hi
  apply cache_frame s i (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;omega)
    (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;omega)
    (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;omega)

theorem selector_scalar {n : ℕ} {delta : ℝ} {s : MachineState}
    (h : ScalarFields n delta s) : ScalarFields n delta (selectorReady s) := by
  apply h.transfer _ (congrFun (setters_memory_reals s).2.2.2 90000)
  intro i hi
  apply selector_frame s i
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi ⊢
  omega

theorem reference_pc {n : ℕ} {A : CMatrix n} {delta : ℝ}
    {p : NLARootLocalStagePotential.Parameters} {s : MachineState}
    (h : Reference n A delta p s) (pc : ℕ) : Reference n A delta p {s with pc:=pc} := by
  exact h.transfer (fun _ _=>rfl) (le_refl _) (fun _ _=>rfl)

theorem matrix_prefix (n d : ℕ) (old new : MachineState)
    (hd : new.indices d=old.indices d)
    (hSpan : old.indices d+2*(n*n) ≤ old.indices 31)
    (hm : ∀ a : ℕ,a<old.indices 31 → new.memory a=old.memory a) :
    matrix n new d=matrix n old d := by
  unfold matrix
  rw [hd]
  exact NLASeedEigenvectorDirectMeaning.matrix_prefix n (old.indices d) (old.indices 31)
    old.memory new.memory hSpan hm

theorem reference_squares_transfer {n : ℕ} {A : CMatrix n} {delta : ℝ}
    {p : NLARootLocalStagePotential.Parameters} {old new : MachineState}
    (h : Reference n A delta p old)
    (hX : new.indices 120002=old.indices 120002)
    (hW : new.indices 120003=old.indices 120003)
    (hm : ∀ a : ℕ,a<old.indices 31 → new.memory a=old.memory a) :
    (∀ i : Fin n,columnSquare n new i=columnSquare n old i) ∧
      (∀ i : Fin n,rowSquare n new i=rowSquare n old i) := by
  have hx:=matrix_prefix n 120002 old new hX h.x_span hm
  have hw:=matrix_prefix n 120003 old new hW h.w_span hm
  constructor
  · intro i
    simp only [columnSquare,hx]
  · intro i
    simp only [rowSquare,hw]

end NLARootLiteralFirstSelection
end
