module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetAllSourceRowsWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentLiveTargetSlotWordsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.LocalTarget
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootGeneralCandidate
  NLARootBatch.ReferenceTransport NLARootBatch.Gather NLARootBatch.Packed NLARootBatch.PrecisionGroups
  NLARootBatch.MomentConstruction NLAFFTClientCauchyDenseCanonicalData NLALocalIterationLowNumeratorFactorization
  NLALocalIterationMixedMomentContraction
open scoped Matrix.Norms.L2Operator
theorem original_target_source {n r l d rank:ℕ}{D:SourceData n r l}{levels:Fin n→ℕ}{z:Fin n→ℂ}{pick:Selected D z}
    {side:Bool}{origin f:MachineState}(low:LowStoredAt D levels side d z pick rank origin f)
    (dim:f.indices 180000=n)(span:f.indices 113707+2*n≤f.indices 31)
    (nodes:∀ i:Fin n,NLAPolynomialDegree.readComplex f.memory (f.indices 113707) i.val=z i):
    let port:=lowSlotBase side
    let U:=rawMatrix f.memory (f.indices (port+1)) (n-d) rank
    let H:=rawMatrix f.memory (f.indices (port+2)) rank (numeratorWidth side r l)
    let x:=fun i:Fin (n-d)=>sourcePole side D (sortedPermutation levels (lowSortedIndex d i))
    let c:=H*originalCofactorMatrix side D z pick
    AllTargetSource side x U (fun i j=>c j i) z (f.indices 31) f ∧
    lowNumerator D levels side d=U*H ∧ Uᴴ*U=diagonal (fun i=>(columnSquare U i:ℂ)) ∧
      (∀i,(1/4:ℝ)≤columnSquare U i ∧ columnSquare U i≤1) ∧ ‖U‖≤1:=by
  intro port U H x c
  obtain ⟨rk,_,us,_,ps,hs,xread,fact,gram,squares,normed,coefs,_⟩:=low.read
  refine ⟨⟨dim,rk,span,ps,us,hs,nodes,xread,?_,?_⟩,fact,gram,squares,normed⟩
  · intro i j;rfl
  · intro i j;exact congrArg (fun m=>m j i) coefs
end NLARootBatch.LocalTarget
end
