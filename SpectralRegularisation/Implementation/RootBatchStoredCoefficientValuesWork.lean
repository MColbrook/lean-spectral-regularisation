module

public import SpectralRegularisation.Implementation.RootBatchStoredCoefficientRowsWork
public import SpectralRegularisation.Implementation.RootBatchCompactCofactorSelectionWork

@[expose] public section

/-! Read a physically gathered row of complex cofactor coordinates.
The runtime depends on the selected row width and the number of
selected rows, and scans the score table once. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Gather
open DeterministicSpectralRegularisation

theorem panel_complex_component {memory input : ℕ→ℝ} {out src s : ℕ} {ids : List ℕ}
    (p : Panel memory input out src (2*s) ids) (i j : ℕ) (hi : i < ids.length) (hj : j<s) :
    NLAPolynomialDegree.readComplex memory out (i*s+j)=
      NLAPolynomialDegree.readComplex input src ((ids.getD i 0)*s+j) := by
  apply Complex.ext
  · have eq:=p i hi (2*j) (by omega)
    change memory (out+2*(i*s+j))=input (src+2*(ids.getD i 0*s+j))
    convert eq using 1 <;> congr 1 <;> ring
  · have eq:=p i hi (2*j+1) (by omega)
    change memory (out+2*(i*s+j)+1)=input (src+2*(ids.getD i 0*s+j)+1)
    convert eq using 1 <;> congr 1 <;> ring

theorem stored_cofactor_rows (a : MachineState) (pc : a.pc=0) (n s m : ℕ)
    (nword : a.indices 131602=n) (width : a.indices 131603=2*s)
    (chosen : (coefficientLabels a).length=m)
    (ls : a.indices 131604+2*s*n≤a.indices 31) (rs : a.indices 131605+2*s*n≤a.indices 31)
    (score : a.indices 114011+2*n≤a.indices 31) :
    ∃ (t : ℕ) (f : MachineState),execute coefficientRowProgram t a=some f ∧ Halted coefficientRowProgram f ∧
      t≤8*n+(24*s+33)*m+17 ∧ f.indices 130857=a.indices 31 ∧
      f.indices 130858=a.indices 31+(2*s)*a.indices 107700 ∧ f.indices 130860=m ∧
      (∀ i<m,∀ j<s,
        NLAPolynomialDegree.readComplex f.memory (f.indices 130857) (i*s+j)=
          NLAPolynomialDegree.readComplex a.memory (a.indices 131604) ((coefficientLabels a).getD i 0*s+j) ∧
        NLAPolynomialDegree.readComplex f.memory (f.indices 130858) (i*s+j)=
          NLAPolynomialDegree.readComplex a.memory (a.indices 131605) ((coefficientLabels a).getD i 0*s+j)) ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) := by
  obtain ⟨t,f,run,halt,clock,first,second,_,cnt,l,r,keep⟩:=coefficient_rows a pc
    (by rwa [nword,width]) (by rwa [nword,width]) (by rwa [nword])
  rw [nword,width,chosen] at clock
  rw [width] at second l r
  refine ⟨t,f,run,halt,by nlinarith only [clock],first,second,cnt.trans chosen,?_,keep⟩
  intro i hi j hj
  have bi : i < (coefficientLabels a).length:=by rwa [chosen]
  exact ⟨panel_complex_component l i j bi hj,panel_complex_component r i j bi hj⟩

end NLARootBatch.Gather
end
