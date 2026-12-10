module

public import SpectralRegularisation.Implementation.LocalIterationLowAdjointCacheWork
public import SpectralRegularisation.Implementation.LocalIterationLowAdjointGeometryWork

@[expose] public section

/-! Prefix invariant for actual rectangular adjoint rows. Source words
stay below the complete contiguous gather buffer and output rectangle. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowAdjointPrefix
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLALocalIterationLowAdjointData NLALocalIterationLowAdjointGeometry
open NLALocalIterationMixedMomentGeometry

theorem prefix_after_row {rows cols S T D e : ℕ} {initial before after : MachineState}
    (hp : Prefix rows cols S T D e initial before) (he : e < cols)
    (hs : S+2*(rows*cols)+2*cols <= T) (hb : T+2*rows <= D)
    (hr : RowResult rows cols S T D e before after) :
    Prefix rows cols S T D (e+1) initial after := by
  have hEnd:=row_end rows cols D e he
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi j
    by_cases hie : i.val=e
    · have hEntry:=source_entry_end rows cols S e j.val he j.isLt
      have hSource:=complex_prefix initial.memory before.memory T S (j.val*cols+e)
        (fun a ha=>hp.memory a (Or.inl ha) (Or.inl (by omega))) (by omega)
      have hWord:=(hr.words j).trans (congrArg star hSource)
      simpa only [hie] using hWord
    · apply Eq.trans _ (hp.words i (by omega) j)
      have hiE : i.val+1 <= e:=by omega
      have hBlock:=Nat.mul_le_mul_left (2*rows) hiE
      have hj : j.val < rows:=j.isLt
      apply Complex.ext
      · exact hr.memory _ (Or.inr (by change T+2*rows <= D+2*(i.val*rows+j.val);omega))
          (Or.inl (by
            change D+2*(i.val*rows+j.val) < D+2*(e*rows)
            nlinarith only [hBlock,hj]))
      · exact hr.memory _ (Or.inr (by change T+2*rows <= D+2*(i.val*rows+j.val)+1;omega))
          (Or.inl (by
            change D+2*(i.val*rows+j.val)+1 < D+2*(e*rows)
            nlinarith only [hBlock,hj]))
  · intro a hT hD
    exact (hr.memory a hT (by omega)).trans (hp.memory a hT hD)
  · intro i hi
    exact (hr.indices i hi).trans (hp.indices i hi)
  · intro i hi
    exact (hr.registers i hi).trans (hp.registers i hi)

theorem prefix_bump {rows cols S T D e : ℕ} {initial s : MachineState}
    (h : Prefix rows cols S T D e initial s) :
    Prefix rows cols S T D e initial (countedLoopBump s 119055 119091 0) := by
  refine ⟨h.words,h.memory,?_,h.registers⟩
  intro i hi
  have hn : i≠119055:=by unfold Outside at hi;omega
  simpa only [countedLoopBump,Function.update_of_ne hn] using h.indices i hi

theorem cache_bump {rows cols S T D e : ℕ} {s : MachineState}
    (h : Cache rows cols S T D e s) :
    Cache rows cols S T D (e+1) (countedLoopBump s 119055 119091 0) := by
  have hf (i : ℕ) (hi : i≠119055) :
      (countedLoopBump s 119055 119091 0).indices i=s.indices i := by
    simp only [countedLoopBump,Function.update_of_ne hi]
  refine ⟨⟨(hf _ (by decide)).trans h.rows,(hf _ (by decide)).trans h.cols,
    (hf _ (by decide)).trans h.source,(hf _ (by decide)).trans h.buffer,
    (hf _ (by decide)).trans h.output⟩,?_,
    (hf _ (by decide)).trans h.zero,(hf _ (by decide)).trans h.one,
    (hf _ (by decide)).trans h.two⟩
  simp [countedLoopBump,h.counter,h.one]

end NLALocalIterationLowAdjointPrefix
end
