module

public import SpectralRegularisation.Implementation.VectorProjectionAxpyLoopWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAVectorProjectionMeaning
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAVectorProjectionMath

theorem words (count u reference residual : ℕ) (initial final : MachineState)
    (h : NLAVectorProjectionAxpyLoop.Result count u reference residual initial final) :
    ∀ j < count,readComplex final.memory residual j =
      readComplex initial.memory residual j -
        coefficient count u reference initial.memory*readComplex initial.memory u j := by
  intro j hj
  apply Complex.ext
  · change final.memory (residual+2*j)=_
    rw [h.memory,memoryBlockWrite_inside initial.memory residual (2*count)
      (outputWord u residual initial.memory (coefficient count u reference initial.memory))
      (2*j) (by omega)]
    exact outputWord_even u residual initial.memory _ j
  · change final.memory (residual+2*j+1)=_
    have haddr : residual+2*j+1=residual+(2*j+1) := by omega
    rw [h.memory,haddr,memoryBlockWrite_inside initial.memory residual (2*count)
      (outputWord u residual initial.memory (coefficient count u reference initial.memory))
      (2*j+1) (by omega)]
    exact outputWord_odd u residual initial.memory _ j

theorem memory_frame (count u reference residual : ℕ) (initial final : MachineState)
    (h : NLAVectorProjectionAxpyLoop.Result count u reference residual initial final) :
    ∀ a,a<residual ∨ residual+2*count ≤ a → final.memory a=initial.memory a := by
  intro a ha
  rw [h.memory]
  exact memoryBlockWrite_outside _ _ _ _ _ ha

theorem source_words (count u reference residual source : ℕ) (initial final : MachineState)
    (h : NLAVectorProjectionAxpyLoop.Result count u reference residual initial final)
    (hSeparate : source+2*count ≤ residual ∨ residual+2*count ≤ source) :
    ∀ j < count,readComplex final.memory source j=readComplex initial.memory source j := by
  intro j hj
  apply Complex.ext
  · change final.memory (source+2*j)=_
    apply memory_frame count u reference residual initial final h
    rcases hSeparate with hs|hs <;> omega
  · change final.memory (source+2*j+1)=_
    apply memory_frame count u reference residual initial final h
    rcases hSeparate with hs|hs <;> omega

end NLAVectorProjectionMeaning
end
