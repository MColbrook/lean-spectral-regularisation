module

public import SpectralRegularisation.Implementation.SeedTriangularJitterMemoryWork
public import SpectralRegularisation.Implementation.RootSeedDiagonalShiftWork
public import SpectralRegularisation.Implementation.MatrixMemoryRefinementWork

@[expose] public section

/-! Matrix meaning of the recursive memory specification. This reuses the
reviewed diagonal-shift operator and its Euclidean norm interpretation. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedTriangularJitterMeaning
open NLASeedTriangularJitterMemory NLAComplexSelectionMemory
  NLASeedDescendingVandermondeMemory NLAMatrixMemoryRefinement NLARootSeedDiagonalShift
open scoped Matrix.Norms.L2Operator

theorem diagonalAddress_eq_flatten (n base i j k : ℕ) (hi : i < n) (hj : j < n) (hk : k < n)
    (h : base+2*(i*n+j)=diagonalAddress n base k) : i=k ∧ j=k := by
  have hflat : i*n+j=k*n+k := by unfold diagonalAddress at h;omega
  have hiEq : i=k := by
    have hd:=congrArg (fun t=>t/n) hflat
    rw [flatten_div n i j hj,flatten_div n k k hk] at hd
    exact hd
  refine ⟨hiEq,?_⟩
  rw [←hiEq] at hflat
  omega

theorem shiftedMemory_imag (n base : ℕ) (step : ℝ) (done : ℕ) (memory : ℕ → ℝ) (i j : ℕ) :
    shiftedMemory n base step done memory (base+2*(i*n+j)+1)=memory (base+2*(i*n+j)+1) := by
  apply shiftedMemory_outside
  intro k hk he
  unfold diagonalAddress at he
  omega

theorem shiftedMemory_word (n base : ℕ) (step : ℝ) (memory : ℕ → ℝ)
    (i j : ℕ) (hi : i < n) (hj : j < n) :
    word (shiftedMemory n base step n memory) base (i*n+j)=
      word memory base (i*n+j)+(if i=j then Complex.ofReal ((i:ℝ)*step) else 0) := by
  have him:=shiftedMemory_imag n base step n memory i j
  by_cases he : i=j
  · subst j
    have hre:=shiftedMemory_processed n base step n i memory hi
    change shiftedMemory n base step n memory (base+2*(i*n+i))=memory (base+2*(i*n+i))+(i:ℝ)*step at hre
    apply Complex.ext <;> simp [word,hre,him]
  · have hre : shiftedMemory n base step n memory (base+2*(i*n+j))=memory (base+2*(i*n+j)) := by
      apply shiftedMemory_outside
      intro k hk haddr
      obtain ⟨hik,hjk⟩:=diagonalAddress_eq_flatten n base i j k hi hj hk haddr
      exact he (hik.trans hjk.symm)
    apply Complex.ext <;> simp [word,hre,him,he]

theorem shiftedMemory_matrix (n base : ℕ) (step : ℝ) (memory : ℕ → ℝ) :
    readMatrix (shiftedMemory n base step n memory) base n=
      shiftedTriangular (readMatrix memory base n) step := by
  ext i j
  have hw:=shiftedMemory_word n base step memory i.val j.val i.is_lt j.is_lt
  by_cases he : i=j
  · subst j
    simpa [readMatrix,shiftedTriangular,shiftDiagonal,Matrix.add_apply,Matrix.diagonal_apply,
      word,NLAMatrixBlockGather.complexWord,Nat.mul_comm] using hw
  · have hv : i.val≠j.val := fun h=>he (Fin.ext h)
    simpa [readMatrix,shiftedTriangular,shiftDiagonal,Matrix.add_apply,Matrix.diagonal_apply,he,hv,
      word,NLAMatrixBlockGather.complexWord,Nat.mul_comm] using hw

theorem shiftedMemory_norm_displacement (n base : ℕ) (step : ℝ) (memory : ℕ → ℝ) (hs : 0 ≤ step) :
    ‖readMatrix (shiftedMemory n base step n memory) base n-readMatrix memory base n‖ ≤ (n:ℝ)*step := by
  rw [shiftedMemory_matrix]
  simpa [shiftedTriangular] using shiftDiagonal_norm_le n step hs

end NLASeedTriangularJitterMeaning
end
