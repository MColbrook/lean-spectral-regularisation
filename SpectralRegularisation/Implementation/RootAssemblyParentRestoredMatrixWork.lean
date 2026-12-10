module


public import SpectralRegularisation.Implementation.RootAssemblyLiteralFlatOutputWork
public import SpectralRegularisation.Implementation.RootAssemblyParentWriteAccessWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridOrigin
open Matrix DeterministicSpectralRegularisation NLARootAssemblyPrivateArena NLARootAssemblyPrivateReturn
 NLAMatrixMemoryRefinement NLARootAssemblyChildReceiver NLARootAssemblyPhysicalChild NLARootAssemblyRetainedCoordinates

/-- Identify the conjugated, updated stored matrix with the perturbation
component of the assembled output in the original problem indexing. -/
theorem restored_matrix {n m base : ℕ} (hm:m≤n) (A:CMatrix n) (sel parent old shifted final:MachineState)
    (data:ParentData n m sel parent) (wr:WrittenBlock n m base parent old shifted final)
    (e:Fin m ↪ Fin n) :
    let S:=readMatrix parent.memory (parent.indices 91063) n
    let J:=readMatrix parent.memory (parent.indices 91064) n
    let F:=readMatrix (viewpoint base final).memory (parent.indices 91065) n
    let z:ℂ:=⟨shifted.registers (bank 0 8),shifted.registers (bank 0 13)⟩
    S*F*J-A=(assembledOutput hm A sel parent e (response 0 base (n-m) old) z).perturbation := by
  intro S J F z
  let T:=readMatrix parent.memory (parent.indices 91065) n
  let q:=cut hm
  let rot:=fun M:CMatrix n=>M.submatrix q q
  let H':=newBlock n m parent (response 0 base (n-m) old) z
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,zero,_⟩:=data
  obtain ⟨upper,lower⟩:=wr
  have blocks:rot F=fromBlocks (rot T).toBlocks₁₁ (rot T).toBlocks₁₂ 0 H':=by
    ext a b
    cases a with
    | inl i =>
      cases b with
      | inl j => exact upper _ _ (Or.inl i.isLt)
      | inr j => exact upper _ _ (Or.inl i.isLt)
    | inr i =>
      cases b with
      | inl j =>
        change F (q (.inr i)) (q (.inl j))=0
        rw [show F (q (.inr i)) (q (.inl j))=T (q (.inr i)) (q (.inl j)) from upper _ _ (Or.inr j.isLt)]
        exact zero _ _ (cut_lower hm i) j.isLt
      | inr j => exact congrFun (congrFun lower i) j
  have mul (M N:CMatrix n):rot M*rot N=rot (M*N):=Matrix.submatrix_mul_equiv M N q q q
  change _=(rot S*fromBlocks (rot T).toBlocks₁₁ (rot T).toBlocks₁₂ 0 H'*rot J).submatrix q.symm q.symm-A
  rw [←blocks,mul,mul]
  congr 1
  ext i j
  simp [rot,Matrix.submatrix]

end NLARootAssemblyGridOrigin
end
