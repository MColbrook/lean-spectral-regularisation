module

public import SpectralRegularisation.Implementation.RootAssemblyMomentStoreLowFactorsWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentActualTargetEnergyWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootGeneralCandidate
  NLARootBatch.ReferenceTransport NLARootBatch.Gather NLARootBatch.Packed NLARootBatch.PrecisionGroups
  NLAFFTClientCauchyDenseCanonicalData NLALocalIterationLowNumeratorFactorization NLALocalIterationMixedMomentContraction
open scoped Matrix.Norms.L2Operator
theorem LowStoredAt.read {n r l d k:ℕ} {D:SourceData n r l} {levels:Fin n→ℕ} {z:Fin n→ℂ}
    {pick:Selected D z} {side:Bool} {origin f:MachineState} (stored:LowStoredAt D levels side d z pick k origin f):
    let port:=lowSlotBase side
    let w:=numeratorWidth side r l
    let U:=rawMatrix f.memory (f.indices (port+1)) (n-d) k
    let H:=rawMatrix f.memory (f.indices (port+2)) k w
    let T:=rawMatrix f.memory (f.indices (port+4)) k n
    f.indices port=k ∧ k≤min (n-d) w ∧ f.indices (port+1)+2*((n-d)*k)≤f.indices 31 ∧
      f.indices (port+2)+2*(k*w)≤f.indices 31 ∧ f.indices (port+3)+2*(n-d)≤f.indices 31 ∧
      f.indices (port+4)+2*(k*n)≤f.indices 31 ∧
      (∀ i:Fin (n-d),NLAPolynomialDegree.readComplex f.memory (f.indices (port+3)) i.val=
        sourcePole side D (sortedPermutation levels (lowSortedIndex d i))) ∧
      lowNumerator D levels side d=U*H ∧ Uᴴ*U=diagonal (fun i=>(columnSquare U i:ℂ)) ∧
      (∀ i,(1/4:ℝ)≤columnSquare U i ∧ columnSquare U i≤1) ∧ ‖U‖≤1 ∧ T=H*originalCofactorMatrix side D z pick ∧
      ∀ j:Fin n,vectorSquare (fun i=>T i j)≤4*vectorSquare (matApply (lowNumerator D levels side d)
        (fun h=>originalCofactorMatrix side D z pick h j)):=by
  intro port w U H T
  have d0:=stored.data
  have uSpan:=d0.uLive
  have hSpan:origin.indices 132780+2*(k*w)≤origin.indices 31:=by simpa only [Nat.mul_assoc] using d0.hLive
  have cSpan:origin.indices 184205+2*(k*n)≤origin.indices 31:=by simpa only [Nat.mul_assoc] using d0.targetsEnd.le
  have Ueq:U=rawMatrix origin.memory (origin.indices 132854) (n-d) k:=by
    dsimp only [U,port];rw [stored.u];ext i j;exact matrix_entry_frame uSpan stored.unchanged i j
  have Heq:H=rawMatrix origin.memory (origin.indices 132780) k w:=by
    dsimp only [H,port];rw [stored.h];ext i j;exact matrix_entry_frame hSpan stored.unchanged i j
  have Teq:T=rawMatrix origin.memory (origin.indices 184205) k n:=by
    dsimp only [T,port];rw [stored.targets];ext i j;exact matrix_entry_frame cSpan stored.unchanged i j
  rw [Ueq,Heq,Teq]
  obtain ⟨fact,gram,squares,op,targets⟩:=d0.factors
  refine ⟨stored.rank,d0.rank,?_,?_,?_,?_,?_,fact,gram,squares,op,targets,stored_target_coefficient_energy d0⟩
  · dsimp only [port];rw [stored.u];exact uSpan.trans stored.span
  · dsimp only [port];rw [stored.h];exact hSpan.trans stored.span
  · dsimp only [port];rw [stored.poles];exact d0.nodesLive.trans stored.span
  · dsimp only [port];rw [stored.targets];exact cSpan.trans stored.span
  · intro i;dsimp only [port];rw [stored.poles]
    apply Eq.trans _ (d0.nodes i);apply pair_preserved
    all_goals apply stored.unchanged;have cap:=d0.nodesLive;have h:=i.isLt;omega
end NLARootBatch.MomentConstruction
end
