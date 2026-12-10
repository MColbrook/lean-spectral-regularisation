module


public import SpectralRegularisation.Implementation.RootAssemblyPublicErrorPublishWork
public import SpectralRegularisation.Implementation.RootAssemblyPublicErrorOutputWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyPublicError
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLAMatrixMemoryRefinement NLARootAssemblyGridOrigin

theorem publish_error_frame (code:Program) (n:ℕ) (A:CMatrix n) (δ:ℝ) (t:ℕ) (old:MachineState)
    (ex:execute code t (initialState n A δ)=some old) (hf:Halted code old):
    let k:=NLALiteralInputCopy.length n
    ∃ (c v:ℕ) (f:MachineState),execute (publishError code) (c+1+2*t+1+v) (initialState n A δ)=some f ∧
      Halted (publishError code) f ∧ c≤6*k+17 ∧ v≤16*(n*n)+11 ∧
      (decodeOutput n f.memory).perturbation=storedParent n k old-A ∧ f.indices 0=k ∧ f.indices 30=n ∧
      f.indices parentSlot=old.indices (NLARootAssemblyPrivateArena.bank 0 150122) ∧
      (∀ j,k≤j → f.memory (k+j)=old.memory j) := by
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
  obtain ⟨v,f,ef,hf',cv,output,after⟩:=error_output n A (storedParent n k old) g num base original actual
  have both:=execute_sequence (protect code) storeError (initialState n A δ) g f _ _ eg hg ef
  have keep (i:ℕ) (hi:i=0 ∨ i=30 ∨ i=parentSlot):f.indices i=g.indices i:=by
    apply execute_keeps_index storeError i _ {g with pc:=0} f _ ef
    rcases hi with rfl|rfl|rfl <;> unfold programKeepsIndex <;> decide
  refine ⟨c,v,_,both,halted_sequence _ _ _ hf',ct,cv,output,(keep 0 (Or.inl rfl)).trans base,(keep 30 (Or.inr (Or.inl rfl))).trans num,(keep _ (Or.inr (Or.inr rfl))).trans parentId,?_⟩
  intro j hj
  exact (after _ (by dsimp [k,NLALiteralInputCopy.length];omega)).trans (mem j)

end NLARootAssemblyPublicError
end
