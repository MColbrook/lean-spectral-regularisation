module

public import SpectralRegularisation.Implementation.BrentKungPowerFamiliesGeometryWork

@[expose] public section

noncomputable section
namespace NLABrentKungPowerFamiliesMemory
open DeterministicSpectralRegularisation NLAPolynomialDegree NLABrentKungPowerFamiliesProgram

theorem readComplex_before {s t : MachineState} (base count limit i : ℕ)
    (hEnd : base+2*count≤limit) (hi : i<count)
    (hMemory : ∀ x,x<limit → t.memory x=s.memory x) :
    readComplex t.memory base i=readComplex s.memory base i := by
  exact NLAPolynomialPadCopy.readComplex_congr base i
    (hMemory _ (by omega)) (hMemory _ (by omega))

theorem baby_word_before_giant (e B r i : ℕ) (hr : r<side e+1) (hi : i<e) :
    NLABrentKungPowerTableData.rowBase e (babyBase e B) r+2*i+1<giantBase e B := by
  have h := NLABrentKungPowerTableData.row_word_in_table e (side e) (babyBase e B) r i (by omega) hi
  simpa only [NLABrentKungPowerFamiliesGeometry.baby_end] using h.2

end NLABrentKungPowerFamiliesMemory
