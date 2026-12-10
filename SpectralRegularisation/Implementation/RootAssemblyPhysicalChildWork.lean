module

public import SpectralRegularisation.Implementation.RootAssemblyAdaptedBasisWork

@[expose] public section

namespace NLARootAssemblyPhysicalChild

open DeterministicSpectralRegularisation Matrix NLARootSeedPhysicalGramVector
open NLARootSeedPhysicalGramRoot NLARootSeedGramMatrices
open NLARootSeedPhysicalGramTriangular NLARootAssemblyAdaptedBasis NLARootSeedPhysicalGramProgram
open scoped Matrix.Norms.L2Operator BigOperators

/-- Restriction to any common row/column index set contracts the spectral norm. -/
theorem principal_norm {n k : ℕ} (e : Fin k ↪ Fin n) (M : CMatrix n) :
    ‖M.submatrix e e‖ ≤ ‖M‖ := by
  classical
  let E : Matrix (Fin n) (Fin k) ℂ := fun i j => if i = e j then 1 else 0
  have right {a : ℕ} (L : Matrix (Fin a) (Fin n) ℂ) (i : Fin a) (j : Fin k) :
      (L * E) i j = L i (e j) := by
    change (∑ a : Fin n, L i a * (if a = e j then 1 else 0)) = _
    simp [mul_ite]
  have left {a : ℕ} (L : Matrix (Fin n) (Fin a) ℂ) (i : Fin k) (j : Fin a) :
      (Eᴴ * L) i j = L (e i) j := by
    change (∑ a : Fin n, star (if a = e i then (1:ℂ) else 0) * L a j) = _
    simp [apply_ite, ite_mul]
  have hId : Eᴴ * E = 1 := by
    ext i j
    rw [left]
    simp [E, Matrix.one_apply, e.injective.eq_iff]
  have hi : ‖(1 : CMatrix k)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr (fun i => by simp)
  have hE : ‖E‖ ≤ 1 := by
    rw [← hId, Matrix.l2_opNorm_conjTranspose_mul_self] at hi
    nlinarith [norm_nonneg E]
  have hEc : ‖Eᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have heq : Eᴴ * M * E = M.submatrix e e := by
    ext i j
    rw [right, left]
    rfl
  rw [←heq]
  calc
    ‖Eᴴ * M * E‖ ≤ ‖Eᴴ * M‖ * ‖E‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Eᴴ‖ * ‖M‖) * ‖E‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
    _ ≤ (1 * ‖M‖) * 1 := by gcongr
    _ = ‖M‖ := by ring

/-- Indices of the trailing block after the retained prefix of size p. -/
def trailing (n p : ℕ) : Fin (n-p) ↪ Fin n where
  toFun i := ⟨p+i.val,by have := i.isLt; omega⟩
  inj' := by intro i j h; apply Fin.ext; simpa using congrArg Fin.val h

/-- The physical Gram–Schmidt execution gives the similarity and an admissible
recursive child on any independent stored coordinate completion of the retained eigenvectors. -/
theorem physical_child {n p source output : ℕ} (hp : p < n) (initial : MachineState)
    (hpc : initial.pc = 0) (hn : initial.indices 0 = n)
    (hs : initial.indices 91060 = source) (ho : initial.indices 91070 = output)
    (hSpan : source+2*(n*n) ≤ output)
    (hf : LinearIndependent ℂ (matrixColumn n source initial.memory))
    (A B : CMatrix n) (δ : ℝ) (hA : ‖A‖ ≤ 1) (hδ : δ < 1/2) (hB : ‖B-A‖ < δ/3)
    (values : Fin n → ℂ)
    (he : ∀ j : Fin n, j.val < p → Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) B
      (matrixColumn n source initial.memory j) = values j • matrixColumn n source initial.memory j) :
    ∃ ticks final, execute gramProgram ticks initial = some final ∧ Halted gramProgram final ∧
      ticks ≤ 600*(n+1)^3 ∧
      let S := storedMatrix n output final.memory
      let J := dual (outputColumn n output final.memory)
      let H := (J*B*S).submatrix (trailing n p) (trailing n p)
      J*S=1 ∧ S*J=1 ∧ ‖S‖≤1 ∧ ‖J‖≤128/127 ∧ ‖S‖*‖J‖≤1.02 ∧
        (∀ i j : Fin n, p ≤ i.val → j.val < p → (J*B*S) i j = 0) ∧
        (∀ i j : Fin n, p ≤ i.val → j.val < p →
          (J*columns (matrixColumn n source initial.memory)) i j = 0) ∧
        ‖H‖ < 2 ∧ ‖(1/2 : ℂ) • H‖ ≤ 1 := by
  obtain ⟨ticks,final,hex,halt,_,hcost,hres⟩ := gramProgram_correct n source output initial hpc hn hs ho hSpan hf
  refine ⟨ticks,final,hex,halt,hcost,?_⟩
  intro S J H
  obtain ⟨hJS,hSJ,hS,hJ,hcond,htri,hflag,_⟩ := physical_prefix hp initial final hres B values he
  have hnorm : ‖B‖ < 1+δ/3 := by
    calc
      ‖B‖ = ‖B-A+A‖ := by rw [sub_add_cancel]
      _ ≤ ‖B-A‖ + ‖A‖ := norm_add_le _ _
      _ < 1+δ/3 := by linarith
  have hH : ‖H‖ < 2 := by
    calc
      ‖H‖ ≤ ‖J*B*S‖ := principal_norm _ _
      _ ≤ ‖J*B‖ * ‖S‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖J‖ * ‖B‖) * ‖S‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ (128/127 * ‖B‖) * 1 := by gcongr
      _ < 2 := by linarith
  refine ⟨hJS,hSJ,hS,hJ,hcond,htri,hflag,hH,?_⟩
  rw [norm_smul]
  norm_num
  linarith

end NLARootAssemblyPhysicalChild
