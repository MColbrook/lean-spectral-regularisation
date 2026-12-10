module


public import SpectralRegularisation.Implementation.RootAssemblyBasisInitializeMetadataWork
public import SpectralRegularisation.Implementation.RootAssemblyBasisRetainedInputsWork
public import SpectralRegularisation.Implementation.RootAssemblyBasisChildInputsWork
public import SpectralRegularisation.Implementation.RootAssemblyBasisFileSpectralInputsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace NLARootAssemblyGridOrigin
open Matrix DeterministicSpectralRegularisation NLARootAssemblyBasisFile NLARootAssemblyBasisWrite NLARootAssemblyPaddedBasis NLAMatrixMemoryRefinement NLABalancedRecoveryStageSequence

def initializeAll:=sequenceProgram prepareRetainedInputs (sequenceProgram prepareChildInputs (sequenceProgram importParents spectralInputs))
def initializeCost (n m d:ℕ):=retainedCost n m+1+(childCost n d+1+
  (((12*(n*n)+13)+1+((12*(n*n)+13)+1+(12*(n*n)+13)))+1+spectralCost n))
def initialized {m n:ℕ} (q:Fin m ⊕ Fin (n-m) ≃ Fin n) (par:MachineState) (o:Output (n-m)) (vals:Fin n→ℂ) (M:File n):File n:=
  let R:=fun i=>readMatrix par.memory (par.indices i) n
  withSpectrum vals (imported (childInputs q o.eigenbasis o.inverseEigenbasis (selectedInputs q M)) (R 91065) (R 91063) (R 91064))

theorem initialize_all {n m base:ℕ} (s par:MachineState) (o:Output (n-m)) (vals:Fin n→ℂ)
    (layout:Layout n base s) (origin:InputMetadata base par s o vals) (hn:0<n) (hm:m≤n)
    (q:Fin m ⊕ Fin (n-m) ≃ Fin n) (low:∀ i:Fin m,(q (.inl i)).val=i.val)
    (high:∀ i:Fin (n-m),(q (.inr i)).val=m+i.val):
    InputFrom n base initializeAll (initializeCost n m (n-m)) s (initialized q par o vals (contents n base s)):=by
  have size:m+(n-m)=n:=by omega
  apply input_then layout (prepare_retained_inputs base hn size q low high s layout origin.origin.childOrder)
  intro g setup first i1 mem1
  have gData:=metadata_after par s g origin i1 mem1
  have gbase:g.indices 150136≤base:=by have z:=gData.afterBases;have y:=gData.pair;omega
  have child:=prepare_child_inputs g setup gData.origin.childOrder size q low high (fun b=>(gData.origin.childRoom b).trans gbase)
  change InputFrom n base prepareChildInputs _ g (childInputs q
    (readMatrix g.memory (childBasisAddress false (n-m) (g.indices 150100)) (n-m))
    (readMatrix g.memory (childBasisAddress true (n-m) (g.indices 150100)) (n-m)) (contents n base g)) at child
  rw [gData.origin.childRead false,gData.origin.childRead true] at child
  apply input_then setup child
  intro h cfg second i2 mem2
  have hData:=metadata_after par g h gData i2 mem2
  have hbase:h.indices 150136≤base:=by have z:=hData.afterBases;have y:=hData.pair;omega
  let R:=fun i=>readMatrix par.memory (par.indices i) n
  have parents:=import_parents h cfg (fun i hi=>(hData.origin.parentRoom i hi).trans hbase)
  change From n base importParents _ h (imported (contents n base h)
    (readMatrix h.memory (h.indices 91065) n) (readMatrix h.memory (h.indices 91063) n) (readMatrix h.memory (h.indices 91064) n)) at parents
  rw [hData.origin.parentRead _ (Or.inl rfl),hData.origin.parentRead _ (Or.inr (Or.inl rfl)),hData.origin.parentRead _ (Or.inr (Or.inr rfl))] at parents
  apply input_then cfg (input_from parents)
  intro j jCfg third i3 mem3
  have jData:=metadata_after par h j hData i3 mem3
  have jbase:j.indices 150136≤base:=by have z:=jData.afterBases;have y:=jData.pair;omega
  have done:=input_from (prepare_spectral j jCfg jbase jData.eigenRoom)
  change InputFrom n base spectralInputs _ j (withSpectrum
    (fun i:Fin n=>NLAPolynomialDegree.readComplex j.memory (j.indices 150136-2*n) i.val) (contents n base j)) at done
  rw [funext jData.eigenWords,third,second,first] at done
  exact done

end NLARootAssemblyGridOrigin
end
