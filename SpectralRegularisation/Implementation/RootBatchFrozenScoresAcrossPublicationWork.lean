module

public import SpectralRegularisation.Implementation.RootBatchFrozenMeasuredScoreWordsWork
public import SpectralRegularisation.Implementation.RootBatchPhysicalCorrectionOperandWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Gather
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootGeneralCandidate NLARootLocalStagePotential
theorem FrozenMeasuredScores.after_prefix {p:Parameters}{r s:ℕ}{D:SourceData p.n r s}{score:Fin p.n→ℝ}{flags:Finset (Fin p.n)}
    {a b:MachineState}(F:FrozenMeasuredScores (p:=p) D score flags a)
    (grow:a.indices 31≤b.indices 31)(old:∀ i,i < a.indices 31 → b.memory i=a.memory i)
    (table:b.indices 114011=a.indices 114011)(count:b.indices 114013=a.indices 114013)
    (cap:b.indices 107700=a.indices 107700)(threshold:b.registers 114001=a.registers 114001):FrozenMeasuredScores (p:=p) D score flags b:=by
  have live:=F.span
  refine ⟨count.trans F.count,cap.trans F.allowed,threshold.trans F.threshold,F.observed,?_,F.nonnegative,F.lower,F.unmarked,?_⟩
  · intro i;rw [table,←F.words i]
    apply Complex.ext <;> simp only [NLAPolynomialDegree.readComplex]
    · apply old;have:=i.isLt;omega
    · apply old;have:=i.isLt;omega
  · rw [table];exact live.trans grow
end NLARootBatch.Gather
end
