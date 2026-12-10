module

public import SpectralRegularisation.Implementation.RootStoredColumnDivisionDataWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootStoredColumnDivision
open DeterministicSpectralRegularisation NLANaturalIndexCode

theorem first_separated (r c src front : ℕ) (hs : src+2*(r*c) ≤ front) :
    NLAOrdinaryRectangularTransposeData.Separated r c src (front+2*c) := by
  right
  nlinarith only [hs]

theorem second_separated (r c front : ℕ) :
    NLAOrdinaryRectangularTransposeData.Separated c r (front+2*c) (outputBase r c front) := by
  right
  unfold outputBase
  nlinarith

theorem transpose_word {r c src dst : ℕ} {a b : ℕ → ℝ}
    (h : ∀ j,j < c → ∀ i,i < r → NLAToomStridedGather.complexWord b dst (r*j+i)=
      NLAToomStridedGather.complexWord a src (c*i+j)) (i : Fin r) (j : Fin c) :
    NLAPolynomialDegree.readComplex b dst (j.val*r+i.val)=
      NLAPolynomialDegree.readComplex a src (i.val*c+j.val) := by
  simpa only [NLAToomStridedGather.complexWord,NLAPolynomialDegree.readComplex,Nat.mul_comm] using
    h j.val j.isLt i.val i.isLt

theorem first_factor (r c front fac : ℕ) (initial after : MachineState)
    (hf : fac+2*c ≤ front)
    (hm : ∀ a,a < front+2*c ∨ front+2*c+2*r*c ≤ a → after.memory a=initial.memory a)
    (j : Fin c) : after.memory (fac+2*j.val)=initial.memory (fac+2*j.val) := by
  exact hm _ (Or.inl (by have hj:=j.isLt; omega))

theorem charged_total (r c x y z : ℕ)
    (hx : x ≤ NLAOrdinaryRectangularTransposeProgram.transposeClock r c)
    (hy : y ≤ NLARootStoredRowDivision.clock c r)
    (hz : z ≤ NLAOrdinaryRectangularTransposeProgram.transposeClock c r) :
    40+1+(x+1+(4+1+(y+1+(4+1+(z+1+(25+1+0)))))) ≤ clock r c := by
  dsimp only [NLAOrdinaryRectangularTransposeProgram.transposeClock,NLARootStoredRowDivision.clock,clock] at *
  nlinarith only [hx,hy,hz]

end NLARootStoredColumnDivision
end
