module


public import SpectralRegularisation.Implementation.RootAssemblyStoredCoordinatesWork
public import SpectralRegularisation.Implementation.RootAssemblyCoordinateNormWork
public import SpectralRegularisation.Implementation.RootAssemblyPhysicalChildWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyRetainedCoordinates
open Matrix DeterministicSpectralRegularisation
open scoped Matrix.Norms.L2Operator

/-- Block and norm data obtained when cutting the actual row-order at m.
The lower-right block is the same one used by the child input routine. -/
theorem cut_geometry {n m : ℕ} (hm : m≤n) (A B T S J : CMatrix n) (δ : ℝ)
    (ht : T=J*B*S) (hjs : J*S=1) (hsj : S*J=1)
    (hcond : ‖S‖*‖J‖≤1.02) (hb : ‖B-A‖<δ/3)
    (htz : ∀ a b:Fin n,m≤a.val → b.val<m → T a b=0) :
    let q:=cut hm
    let rot:=fun M:CMatrix n=>M.submatrix q q
    let T':=rot T
    let H:=T.submatrix (NLARootAssemblyPhysicalChild.trailing n m) (NLARootAssemblyPhysicalChild.trailing n m)
    T'=fromBlocks T'.toBlocks₁₁ T'.toBlocks₁₂ 0 H ∧
    rot S*rot J=1 ∧ rot J*rot S=1 ∧ ‖rot S‖*‖rot J‖≤1.02 ∧
    ‖rot S*fromBlocks T'.toBlocks₁₁ T'.toBlocks₁₂ 0 H*rot J-rot A‖<δ/3 := by
  intro q rot T' H
  have zero : T'.toBlocks₂₁=0:=by
    ext a b
    exact htz _ _ (cut_lower hm a) b.isLt
  have Hsame : T'.toBlocks₂₂=H:=by rfl
  have blocks:= (Matrix.fromBlocks_toBlocks T').symm
  rw [zero,Hsame] at blocks
  have mul (M N:CMatrix n) : rot M*rot N=rot (M*N):=Matrix.submatrix_mul_equiv M N q q q
  have one : rot 1=1:=Matrix.submatrix_one_equiv q
  have nn (M:CMatrix n) : ‖rot M‖=‖M‖:=norm_reindex q M
  refine ⟨blocks,by rw [mul,hsj,one],by rw [mul,hjs,one],by rwa [nn,nn],?_⟩
  rw [←blocks]
  change ‖rot S*rot T*rot J-rot A‖<δ/3
  rw [mul,mul]
  have sim : S*T*J=B := by
    calc S*T*J=(S*J)*B*(S*J) := by rw [ht];simp only [Matrix.mul_assoc]
         _ = _ := by rw [hsj,Matrix.one_mul,Matrix.mul_one]
  rw [sim]
  change ‖rot (B-A)‖<δ/3
  rwa [nn]

end NLARootAssemblyRetainedCoordinates
end
