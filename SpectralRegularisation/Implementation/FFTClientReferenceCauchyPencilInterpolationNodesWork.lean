module

/- Attributed higher-client port of ReferenceCauchyPencilInterpolationNodesWork; original
guarded source SHA256 d2f244e849b94e5ecd13c2dc637f93aa6da73fbf4c23a2bc4475c1ac3585d337.
Actual polynomial execution is retargeted to the proved quotient-FFT backend and fixed
radix32 layout; all runtime dimensions, input norms, source bounds and output/frame meanings
are preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilInterpolationValuesWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilInterpolationNodes
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAReferenceCauchyPencilLayout
open NLAFFTClientReferenceCauchyPencilValuesData (pencilValue)
open NLAFFTClientReferenceCauchyPencilInterpolationProgram NLAFFTClientReferenceCauchyPencilInterpolationCalls
open NLAFFTClientReferenceCauchyPencilInterpolationData NLAFFTClientReferenceCauchyPencilInterpolationMetadata

structure PrefixOutput (radix n k lambda K L R B ticks : ℕ)
    (initial final : MachineState) : Prop where
  execution : execute (interpolationProgram radix) ticks initial=some final
  pc : final.pc=address radix 5
  ready : Ready radix n k B final
  count : final.indices 0=samples n
  nodesBase : final.indices 15=nodeBase radix n k B
  valuesBase : final.indices 16=valueBase radix n k B
  arena : final.indices 17=interpolationBase radix n k B
  nodes : ∀j,j < samples n →
    readComplex final.memory (nodeBase radix n k B) j=NLAScalarCauchyExternalNodes.point (samples n) j
  values : ∀j,j < samples n →
    readComplex final.memory (valueBase radix n k B) j=
      pencilValue n k lambda K L R j initial.memory
  memory : ∀x,x < liveEnd n B ∨ interpolationBase radix n k B≤x → final.memory x=initial.memory x
  indices : ∀i,49200≤ i → final.indices i=initial.indices i
  reals : ∀i,32≤ i → final.registers i=initial.registers i
  clock : ticks≤NLAFFTClientReferenceCauchyPencilValuesProgram.clock radix n k+9*samples n+31

theorem nodes_prefix (radix n k lambda K L R B : ℕ) (hRadix : 32≤radix)
    (s : MachineState) (hp : s.pc=0)
    (hn : s.indices 47600=n) (hk : s.indices 47601=k)
    (hlambda : s.indices 47602=lambda) (hK : s.indices 47603=K)
    (hL : s.indices 47604=L) (hR : s.indices 47605=R) (hB : s.indices 47606=B)
    (hLambda : lambda+2*n≤B) (hKs : K+2*k*k≤B)
    (hLs : L+2*k*n≤B) (hRs : R+2*n*k≤B)
    (hNorm : ∀i,i < n → ‖readComplex s.memory lambda i‖≤2) :
    ∃ticks final,PrefixOutput radix n k lambda K L R B ticks s final := by
  obtain ⟨tv,values,hv⟩:=NLAFFTClientReferenceCauchyPencilInterpolationValues.values_prefix
    radix n k lambda K L R B hRadix s hp hn hk hlambda hK hL hR hB
    hLambda hKs hLs hRs hNorm
  let args:=prepared radix 2 3 nodeAssignments values
  have hArgs:=node_arguments radix n k B values hv.cache hv.valuesBase hv.frontier
  have hSetup : execute (interpolationProgram radix) 6 values=some args := by
    fft_as_aux_lemma =>
      exact (setup_execution radix 2 3 nodeAssignments (by decide) rfl values hv.pc)
  let start : MachineState:={args with pc:=0}
  obtain ⟨tn,node,he,hh,hpc,hBound,hNodes,hAway,hMemory,hIndex,hReal⟩:=
    NLAScalarCauchyExternalNodes.nodeProgram_words_correct (samples n) (nodeBase radix n k B)
      start rfl hArgs.2.1 hArgs.2.2
  let done:=callResult radix 3 4 node
  have hCall : execute (interpolationProgram radix) (tn+1) args=some done := by
    fft_as_aux_lemma =>
      exact (execute_call radix 3 4 NLAScalarCauchyExternalNodeTable.nodeProgram (by decide) rfl
          args node (prepared_pc radix 2 3 nodeAssignments values) tn he hh)
  have hReadyNode : Ready radix n k B node := by
    fft_as_aux_lemma =>
      exact (ready_high_transfer radix n k B 49100 args node hArgs.1 (by decide)
          (fun i hi=>hIndex i (by omega) (by omega) (by omega)))
  have hReadyDone:=ready_callResult radix 3 4 n k B node hReadyNode
  let final:=prepared radix 4 5 interpolationAssignments done
  have hFinalArgs:=interpolation_arguments radix n k B done hReadyDone
  have hLast : execute (interpolationProgram radix) 5 done=some final := by
    fft_as_aux_lemma =>
      exact (setup_execution radix 4 5 interpolationAssignments (by decide) rfl done
          (callResult_pc radix 3 4 node))
  have hMemFinal : final.memory=node.memory := by
    fft_as_aux_lemma =>
      exact ((prepared_memory radix 4 5 interpolationAssignments done).trans
          (callResult_memory radix 3 4 node))
  have hMemArgs : start.memory=values.memory:= by
    fft_as_aux_lemma =>
      exact (prepared_memory radix 2 3 nodeAssignments values)
  have hLive:=nodeBase_ge_live radix n k B
  have hValueSpan:=values_before_nodes radix n k B
  have hPrefix : ∀x,x < nodeBase radix n k B → node.memory x=values.memory x := by
    fft_as_aux_lemma =>
      intro x hx
      exact (hMemory x (Or.inl hx)).trans (congrFun hMemArgs x)
  refine ⟨tv+(6+((tn+1)+5)),final,?_,prepared_pc radix 4 5 interpolationAssignments done,
    hFinalArgs.1,hFinalArgs.2.1,hFinalArgs.2.2.1,hFinalArgs.2.2.2.1,hFinalArgs.2.2.2.2,
    ?_,?_,?_,?_,?_,?_⟩
  · fft_as_aux_lemma =>
      rw [execute_add,hv.execution,Option.bind_some,execute_add,hSetup,Option.bind_some,
        execute_add,hCall,Option.bind_some]
      exact hLast
  · fft_as_aux_lemma =>
      intro j hj
      rw [hMemFinal]
      exact hNodes j hj
  · fft_as_aux_lemma =>
      intro j hj
      rw [hMemFinal]
      have hRead:=NLAOrdinaryRectangularProductWords.read_prefix node.memory values.memory
        (nodeBase radix n k B) (valueBase radix n k B) j hPrefix (by omega)
      exact hRead.trans (hv.values j hj)
  · fft_as_aux_lemma =>
      intro x hx
      rw [hMemFinal]
      have hNode : x < nodeBase radix n k B ∨ nodeBase radix n k B+2*samples n≤x := by
        rcases hx with h|h
        · exact Or.inl (by omega)
        · exact Or.inr h
      have hOld : x < liveEnd n B ∨ nodeBase radix n k B≤x := by
        rcases hx with h|h
        · exact Or.inl h
        · exact Or.inr (by unfold interpolationBase at h;omega)
      exact (hMemory x hNode).trans ((congrFun hMemArgs x).trans (hv.memory x hOld))
  · fft_as_aux_lemma =>
      intro i hi
      exact (setting_high radix 4 5 interpolationAssignments done (Or.inr (Or.inr (Or.inl rfl))) i hi).trans
        ((congrFun (callResult_indices radix 3 4 node) i).trans
          ((hIndex i (by omega) (by omega) (by omega)).trans
            ((setting_high radix 2 3 nodeAssignments values (Or.inr (Or.inl rfl)) i hi).trans
              (hv.indices i hi))))
  · fft_as_aux_lemma =>
      intro i hi
      exact (congrFun (prepared_reals radix 4 5 interpolationAssignments done) i).trans
        ((congrFun (callResult_reals radix 3 4 node) i).trans
          ((hReal i (by omega)).trans
            ((congrFun (prepared_reals radix 2 3 nodeAssignments values) i).trans (hv.reals i hi))))
  · fft_as_aux_lemma =>
      have h:=hv.clock
      omega

end NLAFFTClientReferenceCauchyPencilInterpolationNodes
