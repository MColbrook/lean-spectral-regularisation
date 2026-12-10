module

public import SpectralRegularisation.Implementation.RootPublishInstalledReferenceWork
public import SpectralRegularisation.Implementation.RootReselectFinalArraysWork

@[expose] public section

/-! Any halted word program with stored reference arrays can be wrapped in
the original-input simulator and the verified public-output suffix. -/
noncomputable section
set_option autoImplicit false
namespace NLARootInstalledPublication
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLABalancedRecoveryStageSequence
  NLARootFinalStoredOutput NLARootAssemblyFirstPublicLayout NLAMatrixMemoryRefinement
open scoped Matrix.Norms.L2Operator

def computedOutput (n : ℕ) (A : CMatrix n) (v : MachineState) : Output n :=
  ⟨physicalX n v*diagonal (physicalValues n v)*physicalW n v-A,physicalValues n v,physicalX n v,physicalW n v⟩

theorem decoded_publication :
    ∃ (suffix : Program) (D : ℝ),0<D ∧ ∀ (code : Program) (n : ℕ) (A : CMatrix n) (δ : ℝ) (t : ℕ) (v : MachineState),
    1≤n → execute code t (initialState n A δ)=some v → Halted code v →
    ∃ (u k : ℕ) (w final : MachineState),execute (fixedProgram code) u (initialState n A δ)=some w ∧
      Halted (fixedProgram code) w ∧ w.indices 28=v.indices 114013 ∧ w.indices 29=v.indices 120190 ∧
      execute (sequenceProgram (fixedProgram code) suffix) (u+1+k) (initialState n A δ)=some final ∧
      Halted (sequenceProgram (fixedProgram code) suffix) final ∧ u≤2*t+6*NLALiteralInputCopy.length n+38 ∧
      (k:ℝ)≤D*(n:ℝ)^3 ∧ decodeOutput n final.memory=computedOutput n A v := by
  obtain ⟨suffix,D,hD,run⟩:=exists_output_program
  refine ⟨suffix,D,hD,?_⟩
  intro code n A δ t v hn ex hh
  obtain ⟨u,w,ew,hw,cu,ready⟩:=publish_run code n A δ t v ex hh
  let g:=layout n w
  have lg : Layout.input {w with pc:=0}=g:=by
    simp only [Layout.input,g,layout,ready.dimension]
  obtain ⟨k,s,es,hs,ck,pert,nodes,right,inv⟩:=run {w with pc:=0} g rfl lg ready.live hn
  have all:=execute_sequence _ _ _ _ _ _ _ ew hw es
  refine ⟨u,k,w,_,ew,hw,ready.bad,ready.flag,all,halted_sequence _ _ _ hs,cu,ck,?_⟩
  change decodeOutput n s.memory=computedOutput n A v
  change (decodeOutput n s.memory).perturbation=readMatrix w.memory (w.indices 16) n*
    diagonal (fun i : Fin n=>NLAPolynomialDegree.readComplex w.memory (w.indices 18) i.val)*
    readMatrix w.memory (w.indices 17) n-readMatrix w.memory (w.indices 15) n at pert
  rw [ready.x,ready.z,ready.inv,ready.input] at pert
  have eqv := nodes.trans ready.z
  have eqx := right.trans ready.x
  have eqw := inv.trans ready.inv
  change (decodeOutput n s.memory).eigenvalues=physicalValues n v at eqv
  change (decodeOutput n s.memory).eigenbasis=physicalX n v at eqx
  change (decodeOutput n s.memory).inverseEigenbasis=physicalW n v at eqw
  cases h : decodeOutput n s.memory with
  | mk E z X W =>
    rw [h] at pert eqv eqx eqw
    simp only at pert eqv eqx eqw
    simp only [computedOutput,pert,eqv,eqx,eqw]

theorem publish_correct {n : ℕ} (A : CMatrix n) (v : MachineState) (δ C : ℝ)
    (correct : CorrectOutput A δ C (referenceOutput n A v)) :
    CorrectOutput A δ C (computedOutput n A v) := by
  have eq:=correct.2.2.2.2.1
  change A+(physicalB n v-A)=_ at eq
  rw [show A+(physicalB n v-A)=physicalB n v by abel] at eq
  change physicalB n v=physicalX n v*diagonal (physicalValues n v)*physicalW n v at eq
  have same : computedOutput n A v=referenceOutput n A v:=by unfold computedOutput referenceOutput;rw [←eq]
  rw [same];exact correct

end NLARootInstalledPublication
end
