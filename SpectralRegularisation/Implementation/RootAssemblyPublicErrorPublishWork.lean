module


public import SpectralRegularisation.Implementation.RootAssemblyPublicErrorOutputWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyPublicError
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLAMatrixMemoryRefinement NLARootAssemblyGridOrigin

def publishError (code:Program):Program:=sequenceProgram (protect code) storeError

/-- Publish the perturbation from any terminating parent-matrix computation
at the established strided result address. The original matrix is preserved
by the enclosing copied-input execution until subtraction. -/
theorem publish_error (code:Program) (n:ℕ) (A:CMatrix n) (δ:ℝ) (t:ℕ) (old:MachineState)
    (ex:execute code t (initialState n A δ)=some old) (hf:Halted code old):
    let k:=NLALiteralInputCopy.length n
    ∃ (c v:ℕ) (f:MachineState),execute (publishError code) (c+1+2*t+1+v) (initialState n A δ)=some f ∧
      Halted (publishError code) f ∧ c≤6*k+17 ∧ v≤16*(n*n)+11 ∧
      (decodeOutput n f.memory).perturbation=storedParent n k old-A := by
  intro k
  obtain ⟨c,g,eg,hg,ct,base,num,idx,mem,low⟩:=protect_run code n A δ t old ex hf
  have original:readMatrix g.memory 2 n=A:=by
    rw [NLARootSeedTriangularViews.readMatrix_prefix_eq n 2 k _ _ (by dsimp [k,NLALiteralInputCopy.length];omega) low]
    exact (NLARootSeedLiteralPrelude.literal_inputs n A δ).2.2.2
  have parentId:g.indices parentSlot=old.indices (NLARootAssemblyPrivateArena.bank 0 150122):=idx _
  have actual:readMatrix (fun j=>g.memory (g.indices 0+g.indices 0+4*(g.indices parentSlot+j))) 0 n=storedParent n k old:=by
    ext i j
    rw [NLARootSeedDualRowsMeaning.readMatrix_entry]
    unfold storedParent
    rw [NLARootSeedDualRowsMeaning.readMatrix_entry]
    apply Complex.ext <;>
      simp [NLAPolynomialDegree.readComplex,viewpoint,base,parentId,k,Nat.mul_add,Nat.add_assoc,mem]
  obtain ⟨v,f,ef,hf',cv,output,_⟩:=error_output n A (storedParent n k old) g num base original actual
  have both:=execute_sequence (protect code) storeError (initialState n A δ) g f _ _ eg hg ef
  exact ⟨c,v,_,both,halted_sequence _ _ _ hf',ct,cv,output⟩

end NLARootAssemblyPublicError
end
