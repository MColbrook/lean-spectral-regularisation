module

public import SpectralRegularisation.Implementation.SourceInverseFactorProgramWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceInverseFactorTrace
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLASourceInverseFactorProgram NLARectangularCropRoot NLAStructuredInverseRawInput

/-- Computes all actual inverse-displacement factors by dense/skinny products
and ordinary negation. The input promise is just ordinary metadata and fresh
destinations; no inverse identity or displacement is needed for this execution. -/
theorem factor_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n w k u v left right negative : ℕ) (s : MachineState)
    (h : Inputs n w k u v left right negative s)
    (hK : k+2*n*n ≤ left) (hU : u+2*n*w ≤ left) (hV : v+2*w*n ≤ left)
    (hNext : left+2*n*w ≤ right) (hLast : right+2*w*n ≤ negative) :
    ∃ ticks final, ChainExecution (sources scheme) s ticks final ∧ ticks ≤ clock q R n w ∧
      readRect final.memory left n w=readRect s.memory k n n*readRect s.memory u n w ∧
      readRect final.memory right w n=readRect s.memory v w n*readRect s.memory k n n ∧
      readRect final.memory negative n w= -(readRect s.memory k n n*readRect s.memory u n w) ∧
      Caches n w k u v left right negative final ∧
      (∀ x<left, final.memory x=s.memory x) ∧
      (∀ i, 8000 ≤ i → (i<9010 ∨ 9014 ≤ i) → final.indices i=s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i=s.registers i) := by
  have h0 : Inputs n w k u v left right negative {s with pc:=0} :=
    ⟨h.order,h.width,h.k_eq,h.u_eq,h.v_eq,h.left_eq,h.right_eq,h.negative_eq⟩
  let allocated := run allocationArguments {s with pc:=0}
  have hAllocateCache := allocation_values n w k u v left right negative {s with pc:=0} h0
  obtain ⟨heAlloc,hhAlloc,_⟩ := program_correct allocationArguments {s with pc:=0} rfl
  have hAllocate : ChainExecution [program allocationArguments] s 5 allocated := by
    have ha := ChainExecution.cons (program allocationArguments) [] s allocated allocated 4 0
      heAlloc hhAlloc (ChainExecution.nil allocated)
    simpa using ha
  obtain ⟨tDense,dense,heDense,htDense,hLeftDense,hmDense,hiDense,hrDense⟩ :=
    NLASourceRecoveryProductCalls.dense_call scheme hq 8000 (by decide) denseArguments dense_low
      n w k u left allocated
      (dense_inputs n w k u v left right negative {allocated with pc:=0}
        (reset_cache _ _ _ _ _ _ _ _ allocated hAllocateCache))
  have hDenseCache : Caches n w k u v left right negative dense :=
    cache_transfer _ _ _ _ _ _ _ _ hAllocateCache hiDense
  have hDensePrefix (x : ℕ) (hx : x<left) : dense.memory x=s.memory x :=
    (hmDense x hx).trans (congrFun (run_memory allocationArguments {s with pc:=0}) x)
  have hDenseK : readRect dense.memory k n n=readRect s.memory k n n :=
    readRect_prefix s.memory dense.memory k n n left hK hDensePrefix
  have hDenseV : readRect dense.memory v w n=readRect s.memory v w n :=
    readRect_prefix s.memory dense.memory v w n left hV hDensePrefix
  have hDenseLeft : readRect dense.memory left n w=readRect s.memory k n n*readRect s.memory u n w := by
    simpa only [allocated,run_memory] using hLeftDense
  obtain ⟨tSkinny,skinny,heSkinny,htSkinny,hRightSkinny,hmSkinny,hiSkinny,hrSkinny⟩ :=
    NLASourceRecoveryProductCalls.skinny_call scheme hq 8000 (by decide) skinnyArguments skinny_low
      n w k v right dense
      (skinny_inputs n w k u v left right negative {dense with pc:=0}
        (reset_cache _ _ _ _ _ _ _ _ dense hDenseCache))
  have hSkinnyCache : Caches n w k u v left right negative skinny :=
    cache_transfer _ _ _ _ _ _ _ _ hDenseCache hiSkinny
  have hRightValue : readRect skinny.memory right w n=readRect s.memory v w n*readRect s.memory k n n := by
    rw [hRightSkinny,hDenseV,hDenseK]
  have hLeftSkinny : readRect skinny.memory left n w=readRect s.memory k n n*readRect s.memory u n w := by
    rw [readRect_prefix dense.memory skinny.memory left n w right hNext hmSkinny,hDenseLeft]
  obtain ⟨hCount,hSource,hOutput⟩ :=
    negative_inputs n w k u v left right negative {skinny with pc:=0}
      (reset_cache _ _ _ _ _ _ _ _ skinny hSkinnyCache)
  obtain ⟨tNeg,final,heNeg,htNeg,hNegative,hmNeg,hiNeg,hrNeg⟩ :=
    NLASourceRecoveryArrayCalls.negative_call 8000 (by decide) negativeArguments negative_low n w left negative skinny
      hCount hSource hOutput (Or.inr (by omega))
  have hAll := NLAMatrixLinearForms.chainExecution_append
    (NLAMatrixLinearForms.chainExecution_append
      (NLAMatrixLinearForms.chainExecution_append hAllocate heDense) heSkinny) heNeg
  have hFinalCache : Caches n w k u v left right negative final :=
    cache_transfer _ _ _ _ _ _ _ _ hSkinnyCache hiNeg
  refine ⟨5+tDense+tSkinny+tNeg,final,hAll,?_,?_,?_,?_,hFinalCache,?_,?_,?_⟩
  · dsimp [clock]
    simp only [denseArguments,skinnyArguments,negativeArguments,List.length_cons,List.length_nil] at htDense htSkinny htNeg
    omega
  · rw [readRect_prefix skinny.memory final.memory left n w negative (by omega) hmNeg,hLeftSkinny]
  · rw [readRect_prefix skinny.memory final.memory right w n negative hLast hmNeg,hRightValue]
  · rw [hNegative,hLeftSkinny]
  · intro x hx
    exact (hmNeg x (by omega)).trans ((hmSkinny x (by omega)).trans (hDensePrefix x hx))
  · intro i hi hOutside
    exact (hiNeg i hi).trans ((hiSkinny i hi).trans ((hiDense i hi).trans
      (allocation_frame {s with pc:=0} i hi hOutside)))
  · intro i hi
    exact (hrNeg i hi).trans ((hrSkinny i hi).trans ((hrDense i hi).trans
      (congrFun (run_reals allocationArguments {s with pc:=0}) i)))

end NLASourceInverseFactorTrace
