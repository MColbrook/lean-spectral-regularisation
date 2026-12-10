module

public import SpectralRegularisation.Implementation.RootSeedRowUpdateProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedRowUpdateMachine

theorem rowUpdate_clock_bound (n td tt tc ta : ℕ)
    (hd : td ≤ 18*n+7)
    (ht : tt ≤ NLAOrdinaryRectangularTransposeProgram.transposeClock n n)
    (hc : tc ≤ 12*(n*n)+16) (ha : ta ≤ 18*n+7) :
    22+1+12+1+4+1+td+1+3+1+(11*n+7)+1+4+1+tt+1+5+1+
      NLAOrdinaryRectangularProductProgram.clock 1 n+1+3+1+tc+1+4+1+ta+1+22+1 ≤
        500*(n+1)^2 := by
  have hp := NLAOrdinaryRectangularProductProgram.clock_schoolbook 1 n
  unfold NLAOrdinaryRectangularTransposeProgram.transposeClock at ht
  nlinarith

end NLARootSeedRowUpdateMachine
end
