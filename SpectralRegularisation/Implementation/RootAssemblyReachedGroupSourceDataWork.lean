module

public import SpectralRegularisation.Implementation.RootAssemblyOriginalFourGroupSweepsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceStarter
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLARootBatch.ReferencePrecisionMachine NLARootBatch.ReferenceTransport
  NLARootBatch.PrecisionGroups NLARootBatch.Packed NLAIndividualReferenceSelector NLARootMixedQR
  NLARootBatch.TriangularPreparation NLARootBatch.OccupiedGroups NLARootBatch.GroupDriver
  NLARootBatch.FinalQ NLAResolventTrueVectors
open scoped Matrix.Norms.L2Operator InnerProduct

/-- The two QR factorizations, all counted group rows, two final Q descriptors
and saved cofactor columns are read from a single machine state. -/
def ReachedGroupSources {p:Parameters} {r l:ℕ} (D:SourceData p.n r l) (G:ℕ) (ready out:MachineState):Prop:=
  let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
  let lev:=orderedLevel levels
  let bits:=fun i=>2^lev i
  let x:=fun side i=>observedSource side D.X₀ D.W₀ (sortedPermutation levels i)
  ∃ (Q R U V:CMatrix p.n) (q:Bool→ℕ→ℕ) (raw:Bool→ℕ→ℕ→ℂ),
    QRPrefix le_rfl (x false) bits Q R ∧ QRPrefix le_rfl (x true) bits U V ∧
    (∀ side (g:Fin (groupCount lev)),cachedR lev (extendR (if side then V else R)) g (out.indices 183049)
      (out.indices 31) (out.indices (descriptorArenaPort side)) out.memory ∧
      OriginalReadableThin side D levels (out.indices (descriptorArenaPort side)+21*g.val) (runStart lev g)
        (groupSize lev g) (2^groupLevel lev g) (out.indices 183049) (out.indices 31) out.memory) ∧
    (∀ side,FinalQRecord p.n (finalBits p.n) (tailAddress side out) (out.indices 183049) out.memory (q side)
      (fun b i j=>complexPlane b (raw side i j))) ∧
    (∀ side,finalBasisMatrix p.n (fun b i j=>complexPlane b (raw side i j))=if side then U else Q) ∧
    (∀ side,∀ k,7≤k → q side k=0) ∧ out.indices 180012=groupCount lev ∧ out.indices 178100=p.n ∧
    SourceView p.n levels D.X₀ D.W₀ D.eigenvals (out.indices 180013) out ∧ NumeratorInputs D G out ∧
    out.indices 183041=out.indices 183040+21*(out.indices 180012+1) ∧
    out.indices 180013+5*p.n≤out.indices 183040 ∧ out.indices 183049≤out.indices 31
end NLARootBatch.ReferenceStarter
end
