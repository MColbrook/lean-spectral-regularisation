module

public import SpectralRegularisation.Implementation.RootBatchDerivativeCofactorPairingWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace NLARootBatch.Pairing
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootGeneralCandidate NLAResolventVectorAlgebra
open NLALocalIterationCauchyWeightsData NLALocalIterationCauchyMatrixData NLAResolventVectorDifferentiation
open scoped Matrix.Norms.L2Operator
structure DerivativeInputs {n r s:ℕ} (D:SourceData n r s) (z:Fin n→ℂ) (a:MachineState):Prop where
  dim:order a=n
  queries:NLALocalIterationCauchyWeightsData.queries a=n
  leftRank:NLALocalIterationCauchyWeightsData.leftRank a=s
  rightRank:NLALocalIterationCauchyWeightsData.rightRank a=r
  live:SourcesBefore a
  query:∀ i:Fin n,queryWords a i.val=z i
  pole:∀ i:Fin n,poleWords a i.val=D.eigenvals i
  left:∀ (α:Fin s) (i:Fin n),leftWords a α.val i.val=star (D.S i α)
  right:∀ (β:Fin r) (i:Fin n),rightWords a β.val i.val=D.Q i β
theorem actual_cauchy_derivatives {n r s:ℕ} (D:SourceData n r s) (z:Fin n→ℂ) (away:∀ i j,z i≠D.eigenvals j)
    (a:MachineState) (pc:a.pc=0) (args:DerivativeInputs D z a):
    ∃ t f,execute NLALocalIterationCauchyMatrixProgram.matrixProgram t a=some f ∧ Halted NLALocalIterationCauchyMatrixProgram.matrixProgram f ∧
      t≤NLALocalIterationCauchyMatrixRuntime.rateConstant*r*s*(n+n+4)*(NLAFFTClientScalarLogBounds.logSize (n+n+4))^5+6*s+37 ∧
      NLALocalIterationCauchyMatrixData.Result a f ∧ ∀ (α:Fin s) (β:Fin r) (i:Fin n),
        NLAPolynomialDegree.readComplex f.memory (f.indices 16) ((α.val*r+β.val)*n+i.val)=interactionDerivative D.eigenvals (z i) D.Q D.S α β:=by
  have separate:NLALocalIterationCauchyMatrixData.Away a:=by
    intro i hi j hj
    rw [args.queries] at hi
    rw [args.dim] at hj
    exact (args.query ⟨i,hi⟩).symm ▸ (args.pole ⟨j,hj⟩).symm ▸ away ⟨i,hi⟩ ⟨j,hj⟩
  obtain ⟨t,f,go,stop,_,bound,data⟩:=NLALocalIterationCauchyMatrixExecution.matrixProgram_correct a pc args.live separate
  rw [args.dim,args.leftRank,args.rightRank,args.queries] at bound
  refine ⟨t,f,go,stop,bound.trans (NLALocalIterationCauchyMatrixRuntime.clock_bound n r s n),data,?_⟩
  intro α β i
  have dx:=data.derivatives α.val (args.leftRank.symm ▸ α.isLt) β.val (args.rightRank.symm ▸ β.isLt) i.val (args.queries.symm ▸ i.isLt)
  unfold entryIndex at dx
  rw [args.rightRank,args.queries] at dx
  rw [dx,interactionDerivative_apply]
  unfold entryDerivative NLALocalIterationCauchyDerivativeAlgebra.derivativeSum
  rw [args.dim,←Fin.sum_univ_eq_sum_range,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [args.left α j,args.right β j,args.query i,args.pole j]
  ring
end NLARootBatch.Pairing
end
