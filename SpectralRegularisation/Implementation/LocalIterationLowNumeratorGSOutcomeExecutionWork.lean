module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorGSOutcomeDataWork
public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorGSBodyExecutionWork
public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorPositiveUpdateSemanticsWork
public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorCoefficientCopySemanticsWork
public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorPrologArraysWork

@[expose] public section

/-! Actual body stage records construct its exact zero/positive finite
outcome. Source span/prefix and actual norm-flag meanings are the internal
facts supplied by the produced GS invariant, not successful trace inputs. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorGSOutcomeExecution
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLALocalIterationLowNumeratorGSData NLALocalIterationLowNumeratorGSOutcomeData
open NLALocalIterationLowNumeratorGSGuardData NLALocalIterationLowNumeratorLayout
open NLALocalIterationLowNumeratorFactorization NLALocalIterationMixedMomentContraction
open NLALocalIterationLowNumeratorPrologMeaning

theorem outcome {original initial final : MachineState} {e q : ℕ}
    (h : NLALocalIterationLowNumeratorGSBodyExecution.Result original e q initial final)
    (he : e < original.indices 1)
    (hNorm : ∀ k : Fin (original.indices 1),flags original initial k=columnSquare (basis original initial) k)
    (hPrefix : ∀ a,a < original.indices 31 → initial.memory a=original.memory a)
    (hSource : original.indices 15+2*(original.indices 0*original.indices 1) <= original.indices 31) :
    Outcome original initial final ⟨e,he⟩ := by
  let d:=original.indices 0
  let r:=original.indices 1
  let F:=original.indices 31
  let R:=NLALocalIterationLowNumeratorLayout.residual d r F
  let P:=NLALocalIterationLowNumeratorLayout.projection d r F
  let J : Fin r:=⟨e,he⟩
  rcases h.stages with ⟨p,b,hp,hb,hc⟩
  obtain ⟨hUP,hHP,hFP,hAlpha,hRes,hSquare⟩:=NLALocalIterationLowNumeratorPrologArrays.arrays hp he hNorm hPrefix hSource
  obtain ⟨hHF,hUF,hFF,hPF⟩:=NLALocalIterationLowNumeratorCoefficientCopySemantics.arrays hc he
  have hAlphaFun : (fun k : Fin r=>readComplex p.memory P k.val)=projectedCoefficients original initial J:=funext hAlpha
  have hResFun : (fun i : Fin d=>readComplex p.memory R i.val)=residualVector original initial J:=funext hRes
  rcases hb with ⟨hz,hb⟩|hb
  · subst b
    have hZero : residualVector original initial J=0 := by
      have hv : NLAVectorSquaredSumProgram.value d 1 R p.memory=vectorSquare (residualVector original initial J) :=
        (value_complex d R p.memory).trans (congrArg vectorSquare hResFun)
      apply (vectorSquare_eq_zero_iff _).mp
      exact hv.symm.trans hz
    have hH : coefficients original final=Matrix.updateCol (coefficients original initial) J (projectedCoefficients original initial J) := by
      change coefficients original final=Matrix.updateCol (coefficients original p) J (fun k=>readComplex p.memory P k.val) at hHF
      rwa [hHP,hAlphaFun] at hHF
    exact Or.inl ⟨hZero,hUF.trans hUP,hH,hFF.trans hFP⟩
  · obtain ⟨delta,hDelta,hUB,hFlag,hWindow,hOthers,hPB,hHB⟩:=NLALocalIterationLowNumeratorPositiveUpdateSemantics.arrays hb he
    have hVec : (fun i : Fin d=>readComplex (zeroReady p).memory R i.val/(delta:ℂ))=normalizedVector original initial J delta := by
      funext i
      change readComplex p.memory R i.val/(delta:ℂ)=residualVector original initial J i/(delta:ℂ)
      rw [congrFun hResFun i]
    have hU : basis original final=Matrix.updateCol (basis original initial) J (normalizedVector original initial J delta) := by
      change basis original b=Matrix.updateCol (basis original p) J (fun i=>readComplex (zeroReady p).memory R i.val/(delta:ℂ)) at hUB
      rw [hUP,hVec] at hUB
      exact hUF.trans hUB
    have hBeforeH : coefficients original b=coefficients original initial:=hHB.trans hHP
    have hPFun : (fun k : Fin r=>readComplex b.memory P k.val)=
        Function.update (projectedCoefficients original initial J) J (delta:ℂ) := by
      funext k
      have w:=hPB k
      change readComplex b.memory P k.val=if k.val=e then (delta:ℂ) else readComplex p.memory P k.val at w
      rw [hAlpha k] at w
      by_cases hk : k=J
      · subst k
        simpa [J] using w
      · have hkv : k.val≠e:=fun hh=>hk (Fin.ext hh)
        simp only [Function.update_of_ne hk]
        change readComplex b.memory P k.val=projectionCoefficients (basis original initial) (fun i=>sourceMatrix original i ⟨e,he⟩) k
        simpa only [if_neg hkv] using w
    have hH : coefficients original final=Matrix.updateCol (coefficients original initial) J
        (Function.update (projectedCoefficients original initial J) J (delta:ℂ)) := by
      rw [hBeforeH,hPFun] at hHF
      exact hHF
    refine Or.inr ⟨delta,⟨hDelta,hU,hH,?_,?_,?_⟩⟩
    · rw [hFF,hUF]
      exact hFlag
    · rw [hFF]
      exact hWindow
    · intro k hk
      have hkv : k.val≠e:=fun hh=>hk (Fin.ext hh)
      rw [hFF]
      exact (hOthers k hkv).trans (congrFun hFP k)

end NLALocalIterationLowNumeratorGSOutcomeExecution
end
