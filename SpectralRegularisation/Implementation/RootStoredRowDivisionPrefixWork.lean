module

public import SpectralRegularisation.Implementation.RootStoredRowDivisionSetupWork

@[expose] public section

/-! Exact in-place rectangular row prefix. The factor table stays below
the source, and later row writes preserve every earlier divided entry. -/
noncomputable section
set_option autoImplicit false
namespace NLARootStoredRowDivision
open DeterministicSpectralRegularisation

theorem prefix_after_row {rows cols source factors e : ℕ} {initial before after : MachineState}
    (hp : Prefix rows cols source factors e initial before) (he : e < rows)
    (hs : factors+2*rows ≤ source) (hr : RowResult cols source factors e before after) :
    Prefix rows cols source factors (e+1) initial after := by
  have hFlag : before.memory (factors+2*e)=initial.memory (factors+2*e) :=
    hp.memory _ (Or.inl (by omega))
  have hCurrent (j : Fin cols) :
      NLAPolynomialDegree.readComplex before.memory source (e*cols+j.val)=
        NLAPolynomialDegree.readComplex initial.memory source (e*cols+j.val) := by
    apply Complex.ext
    · exact hp.memory _ (Or.inr (by omega))
    · exact hp.memory _ (Or.inr (by omega))
  have hWord (j : Fin cols) := hr.words j
  simp only [hFlag,hCurrent] at hWord
  have hEnd : source+2*((e+1)*cols)=source+2*(e*cols)+2*cols := by ring
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi j
    by_cases hie : i.val=e
    · simpa only [hie] using hWord j
    · have hEarlier : i.val < e := by omega
      have hMul := Nat.mul_le_mul_right cols (by omega : i.val+1 ≤ e)
      have hBefore : i.val*cols+j.val+1 ≤ e*cols := by nlinarith only [hMul,j.isLt]
      apply Eq.trans _ (hp.words i hEarlier j)
      apply Complex.ext
      · exact hr.memory _ (Or.inl (by nlinarith only [hBefore]))
      · exact hr.memory _ (Or.inl (by nlinarith only [hBefore]))
  · intro a ha
    rw [hEnd] at ha
    apply (hr.memory a (by rcases ha with ha|ha;exact Or.inl (by omega);exact Or.inr ha)).trans
    apply hp.memory a
    rcases ha with ha|ha
    · exact Or.inl ha
    · exact Or.inr (by omega)
  · intro i hi
    exact (hr.indices i hi).trans (hp.indices i hi)
  · intro i hi
    exact (hr.reals i hi).trans (hp.reals i hi)

theorem prefix_bump {rows cols source factors e : ℕ} {initial s : MachineState}
    (h : Prefix rows cols source factors e initial s) :
    Prefix rows cols source factors e initial (countedLoopBump s 123010 123091 0) := by
  refine ⟨h.words,h.memory,?_,h.reals⟩
  intro i hi
  have hn : i≠123010 := by unfold Outside at hi;omega
  simpa only [countedLoopBump,Function.update_of_ne hn] using h.indices i hi

theorem cache_bump {rows cols source factors e : ℕ} {s : MachineState}
    (h : Cache rows cols source factors e s) :
    Cache rows cols source factors (e+1) (countedLoopBump s 123010 123091 0) := by
  have hf (i : ℕ) (hi : i≠123010) :
      (countedLoopBump s 123010 123091 0).indices i=s.indices i := by
    simp only [countedLoopBump,Function.update_of_ne hi]
  refine ⟨⟨(hf _ (by decide)).trans h.rows_eq,(hf _ (by decide)).trans h.cols_eq,
    (hf _ (by decide)).trans h.source_eq,(hf _ (by decide)).trans h.factors_eq⟩,?_,
    (hf _ (by decide)).trans h.zero,(hf _ (by decide)).trans h.one,
    (hf _ (by decide)).trans h.two⟩
  simp [countedLoopBump,h.counter,h.one]

end NLARootStoredRowDivision
end
