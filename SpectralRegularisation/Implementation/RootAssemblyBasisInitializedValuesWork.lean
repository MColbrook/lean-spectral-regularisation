module


public import SpectralRegularisation.Implementation.RootAssemblyBasisInitializeAllWork
public import SpectralRegularisation.Implementation.RootAssemblyCalculatedBlockBasesWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace NLARootAssemblyGridOrigin
open Matrix DeterministicSpectralRegularisation NLARootAssemblyBasisFile NLARootAssemblyBasisWrite NLARootAssemblyPaddedBasis NLAMatrixMemoryRefinement

theorem initialized_matrices {m n:ℕ} (q:Fin m ⊕ Fin (n-m) ≃ Fin n) (par:MachineState)
    (o:Output (n-m)) (vals:Fin n→ℂ) (M:File n):
    let N:=initialized q par o vals M
    let R:=fun i=>readMatrix par.memory (par.indices i) n
    N 0=leading q (M 21) ∧ N 1=leading q (M 23).transpose ∧
    N 2=trailing q o.eigenbasis ∧ N 3=trailing q o.inverseEigenbasis ∧
    N 4=R 91065 ∧ N 5=R 91063 ∧ N 6=R 91064 ∧
    N 16=Matrix.diagonal vals ∧ N 17=(fun _ _=>1) ∧ N 18=1:=by
  intro N R
  obtain ⟨selY,selZ⟩:=selected_fields q M
  exact ⟨selY,selZ,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem initialized_blocks {m n:ℕ} (q:Fin m ⊕ Fin (n-m) ≃ Fin n) (e:Fin m ↪ Fin n)
    (par:MachineState) (o:Output (n-m)) (vals:Fin n→ℂ) (M:File n) (Y Z:CMatrix n)
    (gy:∀ x j,M 21 x (q (.inl j))=Y x (e j)) (gz:∀ x j,M 23 x (q (.inl j))=Z (e j) x):
    let N:=initialized q par o vals M
    (N 0).submatrix q q=retained (d:=n-m) (fun a j=>Y (q (.inl a)) (e j)) ∧
    (N 1).submatrix q q=retained (d:=n-m) (fun j a=>Z (e j) (q (.inl a))) ∧
    (N 2).submatrix q q=exceptional (m:=m) o.eigenbasis ∧
    (N 3).submatrix q q=exceptional (m:=m) o.inverseEigenbasis:=by
  intro N
  obtain ⟨x,w,u,v,_⟩:=initialized_matrices q par o vals M
  rw [show N 0=leading q (M 21) from x,show N 1=leading q (M 23).transpose from w,
    show N 2=trailing q o.eigenbasis from u,show N 3=trailing q o.inverseEigenbasis from v]
  exact ⟨leading_of_gathered q e _ _ gy,leading_of_dual_gather q e _ _ gz,trailing_of_child q _,trailing_of_child q _⟩

end NLARootAssemblyGridOrigin
end
