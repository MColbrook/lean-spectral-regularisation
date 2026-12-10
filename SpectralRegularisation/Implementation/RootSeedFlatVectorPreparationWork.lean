module

public import SpectralRegularisation.Implementation.RootSeedFlatVectorSSAWork
public import SpectralRegularisation.Implementation.RootSeedFlatVectorAlgebraWork

@[expose] public section

/-! Actual ones construction and normalization ABI preparation. The first
stored one proves the source norm is positive for n>=1. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedFlatVectorPreparation
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAPolynomialDegree NLARootSeedFlatVectorProgram NLARootSeedFlatVectorCache
  NLARootSeedFlatVectorState NLARootSeedFlatVectorSSA NLARootSeedFlatVectorAlgebra

def preparationSources : List Program := [program saveAssignments,literalProgram,
  NLAComplexConstantFill.fillProgram,program normAssignments]

structure Result (initial final : MachineState) : Prop where
  cache : Cache initial final
  frame : Frame (initial.indices 31) (initial.indices 31+4*initial.indices 0) initial final
  count : final.indices 59000=initial.indices 0
  source : final.indices 59001=initial.indices 31
  stride : final.indices 59002=1
  output : final.indices 59600=initial.indices 31+2*initial.indices 0
  ones : ∀ j,j < initial.indices 0 → readComplex final.memory (initial.indices 31) j=1
  positive : 0 < NLAVectorSquaredSumProgram.value (initial.indices 0) 1 (initial.indices 31) final.memory

theorem preparation_correct (initial : MachineState) (hp : initial.pc=0) (hn : 1 ≤ initial.indices 0) :
    ∃ final,ChainExecution preparationSources initial (6*initial.indices 0+47) final ∧ Result initial final := by
  obtain ⟨saved,heS,hhS,hCS,hFS,hMS,h0S⟩:=save_correct initial hp
  let lit:=literalState saved
  have hCL : Cache initial lit:=literal_cache hCS
  have hFL:=literal_frame (initial.indices 31) (initial.indices 31+4*initial.indices 0) saved
  have h0L : lit.indices 0=initial.indices 0 := by
    simpa [lit,literalState] using h0S
  rcases literal_values hCS with ⟨hBase,hReal,hImag⟩
  obtain ⟨filled,heF,hhF,_,hWords,hMF,hIF,hRF,_,_,_,_⟩:=
    NLAComplexConstantFill.fillProgram_correct (initial.indices 0) (initial.indices 31) 1
      {lit with pc:=0} rfl h0L hBase (by apply Complex.ext;exact hReal;exact hImag)
  have hpF : ∀ i,ProtectedIndex i → filled.indices i=lit.indices i := by
    intro i hi
    exact hIF i (by have hb:=protected_bound i hi;omega)
  have hCF : Cache initial filled:=hCL.transfer hpF
  have hFF : Frame (initial.indices 31) (initial.indices 31+4*initial.indices 0) lit filled := by
    refine ⟨?_,?_,?_⟩
    · intro a ha
      exact hMF a (by rcases ha with ha|ha;exact Or.inl ha;right;omega)
    · intro i hi
      exact hIF i (by unfold StableIndex at hi;omega)
    · intro i _ _
      exact congrFun hRF i
  obtain ⟨ready,heA,hhA,hCA,hFA,hMA,hEqA⟩:=setter_correct initial filled normAssignments (by simp) hCF
  have hPorts : ready.indices 59000=initial.indices 0 ∧ ready.indices 59001=initial.indices 31 ∧
      ready.indices 59002=1 ∧ ready.indices 59600=initial.indices 31+2*initial.indices 0 := by
    rw [hEqA]
    exact norm_values (hCF.transfer (fun _ _ => rfl))
  have hOnes : ∀ j,j < initial.indices 0 → readComplex ready.memory (initial.indices 31) j=1 := by
    intro j hj
    rw [hMA]
    exact hWords j hj
  have heA4 : execute (program normAssignments) 4 {filled with pc:=0}=some ready := by
    simpa only [assignment_lengths.2.1] using heA
  refine ⟨ready,?_,⟨hCA,hFS.trans (hFL.trans (hFF.trans hFA)),hPorts.1,hPorts.2.1,
    hPorts.2.2.1,hPorts.2.2.2,hOnes,ones_positive _ _ _ hn hOnes⟩⟩
  have hTicks : 32+1+(3+1+((6*initial.indices 0+4)+1+(4+1+0)))=6*initial.indices 0+47 := by omega
  rw [←hTicks]
  exact .cons _ _ initial saved ready 32 _ heS hhS
    (.cons _ _ saved lit ready 3 _ (literal_execute saved) (literal_halted saved)
      (.cons _ _ lit filled ready (6*initial.indices 0+4) _ heF hhF
        (.cons _ [] filled ready ready 4 0 heA4 hhA (.nil ready))))

end NLARootSeedFlatVectorPreparation
end
