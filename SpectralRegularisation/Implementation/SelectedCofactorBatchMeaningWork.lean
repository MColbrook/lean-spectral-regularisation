module

public import SpectralRegularisation.Implementation.SelectedCofactorBatchLayoutWork
public import SpectralRegularisation.Implementation.AdjugateVectorContractWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLASelectedCofactorBatchMeaning
open DeterministicSpectralRegularisation NLAAdjugateMinorAlgebra
open NLAAdjugateVectorContract NLASelectedCofactorBatchLayout

def maximal {k : ℕ} (M : CMatrix k) (row col : Fin k) : Prop :=
  ∀i j : Fin k,‖M i j‖≤ ‖M row col‖

def selectedValue {k : ℕ} (column : Bool) (M : CMatrix k)
    (row col i : Fin k) : ℂ := if column then M i col else M row i

theorem readComplex_polynomial (memory : ℕ→ℝ) (base i : ℕ) :
    NLAAdjugateMinorAlgebra.readComplex memory base i=
      NLAPolynomialDegree.readComplex memory base i := rfl

theorem flat_index_lt (k : ℕ) (i j : Fin k) : i.val*k+j.val<k*k := by
  have h:=Nat.mul_le_mul_right k (Nat.succ_le_of_lt i.isLt)
  nlinarith only [h,j.isLt]

theorem result_selected (column : Bool) (k source output : ℕ)
    (initial final : MachineState) (h : Result k source output initial final)
    (hk : 0<k) :
    ∃row col : Fin k,final.indices 1=row.val ∧ final.indices 2=col.val ∧
      maximal (matrixWords initial.memory source k).adjugate row col ∧
      (∀i j : Fin k,
        ‖(matrixWords initial.memory source k).adjugate i j‖=
          ‖(matrixWords initial.memory source k).adjugate row col‖ →
            row.val*k+col.val≤ i.val*k+j.val) ∧
      (∀i : Fin k,readComplex final.memory (selectedBase column k output) i.val=
        selectedValue column (matrixWords initial.memory source k).adjugate row col i) := by
  obtain ⟨q,hq,hrow,hcol,hflag,hnorm,hmax,hfirst⟩:=h.positive hk
  have hrowBound : q/k<k := (Nat.div_lt_iff_lt_mul hk).2 hq
  let row : Fin k:=⟨q/k,hrowBound⟩
  let col : Fin k:=⟨q%k,Nat.mod_lt q hk⟩
  have hIndex : row.val*k+col.val=q := by
    dsimp only [row,col]
    simpa only [Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div q k
  have hA (i j : Fin k) : readComplex final.memory output (i.val*k+j.val)=
      (matrixWords initial.memory source k).adjugate i j :=
    congrFun (congrFun h.table i) j
  have hChosen : readComplex final.memory output q=
      (matrixWords initial.memory source k).adjugate row col := by
    rw [←hIndex,hA row col]
  refine ⟨row,col,hrow,hcol,?_,?_,?_⟩
  · intro i j
    have hm:=hmax (i.val*k+j.val) (flat_index_lt k i j)
    simpa only [hA i j,hChosen] using hm
  · intro i j he
    rw [hIndex]
    apply hfirst (i.val*k+j.val) (flat_index_lt k i j)
    simpa only [hA i j,hChosen] using he
  · intro i
    cases column with
    | false =>
      simpa only [selectedBase,selectedValue,Bool.false_eq_true,↓reduceIte] using
        h.row row i hrow.symm
    | true =>
      simpa only [selectedBase,selectedValue,↓reduceIte] using h.column i col hcol.symm

end NLASelectedCofactorBatchMeaning
