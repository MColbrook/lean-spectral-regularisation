module

public import SpectralRegularisation.Implementation.RootRecursiveCertifiedFactorBodyWork
public import SpectralRegularisation.Implementation.RootDerivativeReturnExecutionWork

@[expose] public section

/-! Natural-word caps imply bounds for the actual saved-frame decoders.
The cap concerns the values already saved by the fixed programs, rather than
a supplied execution time. The extra placed-program halt/jump tick is retained.
Attribution: NaturalStackFrames.decodeWork_bound is unchanged checked reuse. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSavedReturnClock
open NLARootRecursiveFrames NLARootFactorReturn

theorem factor_returnClock_bound (values : List ℕ) (cap : ℕ)
    (hLength : values.length=16) (hBound : ∀ q∈values,q≤cap) :
    NLARootFactorReturn.returnClock values≤176*Nat.clog 2 (cap+1)+240 := by
  have h:=NLANaturalStackFrames.decodeWork_bound values cap hBound
  rw [hLength] at h
  unfold NLARootFactorReturn.returnClock
  omega

theorem derivative_returnClock_bound (values : List ℕ) (cap : ℕ)
    (hLength : values.length=16) (hBound : ∀ q∈values,q≤cap) :
    NLARootDerivativeReturnExecution.returnClock values≤176*Nat.clog 2 (cap+1)+237 := by
  have h:=NLANaturalStackFrames.decodeWork_bound values cap hBound
  rw [hLength] at h
  unfold NLARootDerivativeReturnExecution.returnClock
  omega

theorem factor_words_returnClock_bound
    (m b source arena top phase B k inner outer firstRoots firstFront Fo Go tag cap : ℕ)
    (hBound : ∀ q∈returnWords m b source arena top phase B k inner outer firstRoots firstFront Fo Go tag,q≤cap) :
    NLARootFactorReturn.returnClock (returnWords m b source arena top phase B k inner outer firstRoots firstFront Fo Go tag)
      ≤176*Nat.clog 2 (cap+1)+240 :=
  factor_returnClock_bound _ cap (returnWords_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) hBound

theorem derivative_words_returnClock_bound
    (m b source arena top phase B d childSource childArena request cap : ℕ)
    (hBound : ∀ q∈savedWords m b source arena top phase B d childSource childArena request,q≤cap) :
    NLARootDerivativeReturnExecution.returnClock (savedWords m b source arena top phase B d childSource childArena request)
      ≤176*Nat.clog 2 (cap+1)+237 :=
  derivative_returnClock_bound _ cap (savedWords_length _ _ _ _ _ _ _ _ _ _ _) hBound

theorem placed_factor_words_returnClock_bound
    (m b source arena top phase B k inner outer firstRoots firstFront Fo Go tag cap : ℕ)
    (hBound : ∀ q∈returnWords m b source arena top phase B k inner outer firstRoots firstFront Fo Go tag,q≤cap) :
    NLARootFactorReturn.returnClock (returnWords m b source arena top phase B k inner outer firstRoots firstFront Fo Go tag)+1
      ≤176*Nat.clog 2 (cap+1)+241 := by
  have h:=factor_words_returnClock_bound m b source arena top phase B k inner outer firstRoots firstFront Fo Go tag cap hBound
  omega

theorem placed_derivative_words_returnClock_bound
    (m b source arena top phase B d childSource childArena request cap : ℕ)
    (hBound : ∀ q∈savedWords m b source arena top phase B d childSource childArena request,q≤cap) :
    NLARootDerivativeReturnExecution.returnClock (savedWords m b source arena top phase B d childSource childArena request)+1
      ≤176*Nat.clog 2 (cap+1)+238 := by
  have h:=derivative_words_returnClock_bound m b source arena top phase B d childSource childArena request cap hBound
  omega

theorem factor_tailOverhead_bound
    (m request k source parentArena work top phase Fo Go tag frame cap : ℕ)
    (hFirst : ∀ q∈returnWords m (NLARootStableResult.effectiveRequest m request) source work top phase
      (NLARootPrecisionProgram.precisionB m (NLARootStableResult.effectiveRequest m request)) k
      (NLARootFactorNormalization.innerSource frame) (NLARootFactorNormalization.outerSource 4 k frame) 0 0 Fo Go tag,q≤cap)
    (hSecond : tag=1 → ∀ q∈returnWords m (NLARootStableResult.effectiveRequest m request) source work top phase
      (NLARootPrecisionProgram.precisionB m (NLARootStableResult.effectiveRequest m request)) k
      (NLARootFactorNormalization.innerSource frame) (NLARootFactorNormalization.outerSource 4 k frame)
      parentArena (NLARootFactorNormalization.childArena 4 m k frame) Fo Go tag,q≤cap) :
    NLARootRecursiveCertifiedFactorBody.tailOverhead m request k source parentArena work top phase Fo Go tag frame
      ≤352*Nat.clog 2 (cap+1)+23*k+23*m+661 := by
  have h0:=factor_words_returnClock_bound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cap hFirst
  unfold NLARootRecursiveCertifiedFactorBody.tailOverhead
  dsimp only
  split_ifs with ht
  · have h1:=factor_words_returnClock_bound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cap (hSecond ht)
    omega
  · omega

theorem factor_overhead_bound
    (m request k source parentArena work top phase Fo Go tag frame cap : ℕ)
    (hFirst : ∀ q∈returnWords m (NLARootStableResult.effectiveRequest m request) source work top phase
      (NLARootPrecisionProgram.precisionB m (NLARootStableResult.effectiveRequest m request)) k
      (NLARootFactorNormalization.innerSource frame) (NLARootFactorNormalization.outerSource 4 k frame) 0 0 Fo Go tag,q≤cap)
    (hSecond : tag=1 → ∀ q∈returnWords m (NLARootStableResult.effectiveRequest m request) source work top phase
      (NLARootPrecisionProgram.precisionB m (NLARootStableResult.effectiveRequest m request)) k
      (NLARootFactorNormalization.innerSource frame) (NLARootFactorNormalization.outerSource 4 k frame)
      parentArena (NLARootFactorNormalization.childArena 4 m k frame) Fo Go tag,q≤cap) :
    NLARootRecursiveCertifiedFactorBody.factorOverhead m request k source parentArena work top phase Fo Go tag frame
      ≤NLARootFactorNormalization.clock 4 m k+352*Nat.clog 2 (cap+1)+23*k+23*m+662 := by
  have h:=factor_tailOverhead_bound m request k source parentArena work top phase Fo Go tag frame cap hFirst hSecond
  unfold NLARootRecursiveCertifiedFactorBody.factorOverhead
  omega

end NLARootSavedReturnClock
end
