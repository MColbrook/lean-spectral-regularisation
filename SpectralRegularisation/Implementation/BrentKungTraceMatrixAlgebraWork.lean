module

public import SpectralRegularisation.Implementation.BrentKungPowerFamiliesRateExecutionWork
public import SpectralRegularisation.Implementation.BrentKungBlockRuntimeWork

@[expose] public section

noncomputable section
namespace NLABrentKungTraceMatrixAlgebra
open Polynomial Matrix DeterministicSpectralRegularisation NLAPolynomialDegree
  NLABrentKungBlockMemory NLABrentKungPowerFamiliesProgram
open scoped BigOperators

theorem readRect_apply_word (memory : ℕ → ℝ) (base rows cols : ℕ) (r : Fin rows) (c : Fin cols) :
    readRect memory base rows cols r c=readComplex memory base (cols*r.val+c.val) := by
  simp [readRect,NLARectangularTileGeometry.readCell,NLARectangularTileGeometry.address,
    readComplex,Nat.mul_comm]

/-- The actual stored Laurent rows and ordinary baby transpose have the
source power traces as their ordinary matrix product, including repeated roots. -/
theorem stored_product_entry (e k left right : ℕ) (he : 0<e) (p M : ℂ[X])
    (hM : M.Monic) (hDegree : M.natDegree=e) (memory : ℕ → ℝ)
    (hLeft : ∀ j<k,∀ i<e,readComplex memory
      (NLABrentKungLaurentTableData.rowBase e left j) i=
      (NLABrentKungLaurentTableData.rowPolynomial e
        (NLABrentKungPowerTableAlgebra.powerResidue M
          (NLABrentKungPowerTableAlgebra.powerResidue M p k) j) M).coeff i)
    (hRight : ∀ i<e,∀ a<k,readComplex memory right (k*i+a)=
      (NLABrentKungPowerTableAlgebra.powerResidue M p a).coeff i)
    (j a : Fin k) :
    (readRect memory left k e*readRect memory right e k) j a=
      NLABrentKungTraceFunctional.traceFunctional M (p^(a.val+k*j.val)) := by
  rw [Matrix.mul_apply]
  have hRows : (∑ i : Fin e,readRect memory left k e j i*readRect memory right e k i a)=
      ∑ i : Fin e,
        (NLABrentKungLaurentTableData.rowPolynomial e
          (NLABrentKungPowerTableAlgebra.powerResidue M
            (NLABrentKungPowerTableAlgebra.powerResidue M p k) j.val) M).coeff i.val*
        (NLABrentKungPowerTableAlgebra.powerResidue M p a.val).coeff i.val := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [readRect_apply_word,readRect_apply_word]
    have hRow := hLeft j.val j.isLt i.val i.isLt
    change readComplex memory (NLABrentKungPowerTableData.rowBase e left j.val) i.val=_ at hRow
    rw [NLABrentKungPowerFamiliesTransposeCall.readComplex_row] at hRow
    rw [hRow,hRight i.val i.isLt a.val a.isLt]
  rw [hRows,Fin.sum_univ_eq_sum_range (fun i : ℕ=>
    (NLABrentKungLaurentTableData.rowPolynomial e
      (NLABrentKungPowerTableAlgebra.powerResidue M
        (NLABrentKungPowerTableAlgebra.powerResidue M p k) j.val) M).coeff i*
      (NLABrentKungPowerTableAlgebra.powerResidue M p a.val).coeff i) e]
  rw [NLABrentKungBabyGiantAlgebra.baby_giant_pairing_reduced_base e k a.val j.val p M he hM hDegree]
  apply Finset.sum_congr rfl
  intro i hi
  exact mul_comm _ _

/-- Row-major matrix output already stores traces0,...,e in order. Quotient
and remainder below occur only in the mathematical index proof, not as opcodes. -/
theorem flat_trace_prefix (e k left right output : ℕ) (he : 0<e) (hk : 0<k) (hStrict : e<k*k)
    (p M : ℂ[X]) (hM : M.Monic) (hDegree : M.natDegree=e) (before after : ℕ → ℝ)
    (hLeft : ∀ j<k,∀ i<e,readComplex before
      (NLABrentKungLaurentTableData.rowBase e left j) i=
      (NLABrentKungLaurentTableData.rowPolynomial e
        (NLABrentKungPowerTableAlgebra.powerResidue M
          (NLABrentKungPowerTableAlgebra.powerResidue M p k) j) M).coeff i)
    (hRight : ∀ i<e,∀ a<k,readComplex before right (k*i+a)=
      (NLABrentKungPowerTableAlgebra.powerResidue M p a).coeff i)
    (hProduct : NLAMatrixMemoryRefinement.readMatrix after output k=
      readRect before left k e*readRect before right e k) :
    ∀ i≤e,readComplex after output i=NLABrentKungTraceFunctional.traceFunctional M (p^i) := by
  intro i hi
  have hIndex : i<k*k := hi.trans_lt hStrict
  have hJ : i/k<k := (Nat.div_lt_iff_lt_mul hk).mpr hIndex
  have hA : i%k<k := Nat.mod_lt i hk
  let j : Fin k := ⟨i/k,hJ⟩
  let a : Fin k := ⟨i%k,hA⟩
  have hStored := congrFun (congrFun hProduct j) a
  change readComplex after output (k*(i/k)+i%k)=_ at hStored
  have hPair := stored_product_entry e k left right he p M hM hDegree before hLeft hRight j a
  change _=NLABrentKungTraceFunctional.traceFunctional M (p^(i%k+k*(i/k))) at hPair
  rw [Nat.mod_add_div] at hPair
  have hNatural := Nat.mod_add_div i k
  rw [show k*(i/k)+i%k=i by omega] at hStored
  exact hStored.trans hPair

end NLABrentKungTraceMatrixAlgebra
