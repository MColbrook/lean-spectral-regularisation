module

public import SpectralRegularisation.Implementation.RootComplexPairMixMemoryWork
public import SpectralRegularisation.Implementation.VectorAddressSeparationWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootComplexPairMix

theorem cellSeparated_of_stride (n a b stride : ℕ) (hstride : 2 ≤ stride)
    (hcross : ∀i, i < n → ∀j, j < n → ∀u, u < 2 → ∀v, v < 2 →
      a+stride*i+u ≠ b+stride*j+v) : CellSeparated n a b stride := by
  have own (base i j u v : ℕ) (hu : u < 2) (hv : v < 2)
      (heq : base+stride*i+u=base+stride*j+v) : i=j ∧ u=v := by
    by_cases h : i=j
    · subst j
      exact ⟨rfl,by omega⟩
    · exact False.elim (NLAVectorAddressSeparation.strided_words_ne base stride i j u v hstride h hu hv heq)
  exact ⟨fun i _ j _ u hu v hv => own a i j u v hu hv,
    fun i _ j _ u hu v hv => own b i j u v hu hv,hcross⟩

theorem row_cells_separated (base n p q : ℕ) (hpq : p ≠ q) :
    CellSeparated n (base+2*(n*p)) (base+2*(n*q)) 2 := by
  apply cellSeparated_of_stride n _ _ 2 (by decide)
  intro i hi j hj u hu v hv
  convert NLAVectorAddressSeparation.row_words_ne base n p q i j u v hpq hi hj hu hv using 1 <;> ring

theorem column_cells_separated (base n p q : ℕ) (hp : p < n) (hq : q < n) (hpq : p ≠ q) :
    CellSeparated n (base+2*p) (base+2*q) (2*n) := by
  apply cellSeparated_of_stride n _ _ (2*n) (by omega)
  intro i hi j hj u hu v hv
  convert NLAVectorAddressSeparation.column_words_ne base n p q i j u v hp hq hpq hu hv using 1 <;> ring

end NLARootComplexPairMix
end
