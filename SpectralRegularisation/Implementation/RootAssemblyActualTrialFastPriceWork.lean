module

public import SpectralRegularisation.Implementation.DenseSkinnyRuntimeWork
public import SpectralRegularisation.Implementation.SkinnyDenseRuntimeWork
public import SpectralRegularisation.Implementation.UniformThinProductRuntimeWork
public import SpectralRegularisation.Implementation.GeneralRectangularProductRootWork
public import SpectralRegularisation.Implementation.LocalIterationLowAdjointProgramWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ActualTrial
open NLAUniformThinProductRuntime
def trialFastClock (q w n l : ℕ) : ℕ := NLADenseSkinnyRoot.rootClock q w n l+
  NLASkinnyDenseProgram.rootClock q w n l+NLAUniformThinProductRoot.rootClock q w n l
def trialClock (q w n r l : ℕ) : ℕ := trialFastClock q w n l+
  NLAGeneralRectangularProductProgram.clock n l r+NLALocalIterationLowAdjointProgram.clock n l+18*(n*n)+110
/-- The three fast products use one square multiplication exponent. -/
theorem trial_fast_clock {q w : ℕ} {ω C : ℝ} (e : 2 < ω) (pos : 0 < C)
    (squares : ∀ v : ℕ, (NLAUniformMatrixRoot.rootClock q w v : ℝ) ≤ C*((max 1 v : ℕ) : ℝ)^ω) :
    ∃ K : ℝ, 0<K ∧ ∀ n l : ℕ, l≤n → (trialFastClock q w n l : ℝ) ≤ K*sizeWeight n l ω := by
  obtain ⟨D,dPos,dc⟩:=NLADenseSkinnyRuntime.rootClock_bound_of_square_clock q w ω C e pos squares
  obtain ⟨S,sPos,sc⟩:=NLASkinnyDenseRuntime.rootClock_bound_of_dense_clock q w ω D e dPos dc
  obtain ⟨U,uPos,uc⟩:=rootClock_bound_of_square_clock q w ω C e pos squares
  refine ⟨D+S+U,by positivity,?_⟩
  intro n l le
  have cap : l≤16*max 1 n:=by omega
  simp only [trialFastClock,Nat.cast_add,add_mul]
  linarith only [dc n l cap,sc n l cap,uc n l cap]

theorem trial_other_clock (q w n r l k : ℕ) (rnk:r≤k+1) (width:l≤k+1) :
    trialClock q w n r l ≤ trialFastClock q w n l+18*(n*n)+240*(n+1)*(k+2)^2 := by
  have a:=Nat.mul_le_mul rnk width
  have b:=Nat.mul_le_mul_left n a
  have c:=Nat.mul_le_mul_left n width
  dsimp [trialClock,NLAGeneralRectangularProductProgram.clock,NLALocalIterationLowAdjointProgram.clock,NLALocalIterationLowAdjointProgram.bodyBound]
  nlinarith only [a,b,c,width]
end NLARootBatch.ActualTrial
end
