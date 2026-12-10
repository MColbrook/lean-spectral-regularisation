module

public import SpectralRegularisation.Implementation.RootAssemblyStoredProjectorsWork

@[expose] public section


noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyFirstNonterminal
open DeterministicSpectralRegularisation Matrix NLARootLiteralFirstSelection
open NLARootAssemblyFirstStop NLARootAssemblyRetainedInput NLARootAssemblyPhysicalChild
open NLARootSeedPhysicalGramVector NLARootSeedGramMatrices NLARootSeedPhysicalGramTriangular
open NLARootSeedPhysicalGramProgram
open scoped Matrix.Norms.L2Operator BigOperators

/-- The physical similarity and child norm proof of retained_from_basis can
be reused after any number of corrections. It consumes the current matrix,
its inverse pair, its measured delta/3 error and its retained projector
bounds at the recorded nearest-neighbour distances. -/
theorem retained_current_basis {n m source out : ℕ} (hm : m<n)
    {A : CMatrix n} {δ : ℝ} {s : MachineState}
    (hA : ‖A‖≤1) (close : ‖matrix n s 120001-A‖<δ/3)
    (inv : matrix n s 120002*matrix n s 120003=1 ∧ matrix n s 120003*matrix n s 120002=1)
    (diag : matrix n s 120001=matrix n s 120002*diagonal (nodes n s)*matrix n s 120003)
    (hh : δ<1/2) (e : Fin m ↪ Fin n) (gc final : MachineState)
    (certificate : NLARootSeedTriangularViews.Basis n out (matrixColumn n source gc.memory) final.memory)
    (hpre : ∀ i : Fin m, matrixColumn n source gc.memory (Fin.castLE hm.le i) =
      NLARootAssemblyRetainedInput.col (matrix n s 120002) (e i))
    (gap : Fin n→ℝ) (hgood : ∀ i : Fin m, ‖basisProjector (matrix n s 120002) (matrix n s 120003) (e i)‖ ≤ s.registers 114001*gap (e i)) :
      let B:=matrix n s 120001
      let X:=matrix n s 120002
      let W:=matrix n s 120003
      let S:=storedMatrix n out final.memory
      let J:=dual (outputColumn n out final.memory)
      let T:=J*B*S
      let Y:=J*X
      let Z:=W*S
      let H:=T.submatrix (trailing n m) (trailing n m)
      J*S=1 ∧ S*J=1 ∧ ‖S‖*‖J‖≤1.02 ∧ Y*Z=1 ∧ Z*Y=1 ∧
      T=Y*diagonal (nodes n s)*Z ∧ ‖H‖≤1.02*(1+δ/3) ∧ ‖(1/2:ℂ)•H‖≤1 ∧
      (∀ a b : Fin n, m≤a.val → b.val<m → T a b=0) ∧
      ∀ i : Fin m, let P:=basisProjector Y Z (e i)
        (∀ a : Fin n, m≤a.val → Y a (e i)=0) ∧
        (∀ a b : Fin n, m≤a.val → P a b=0) ∧
        P*T=nodes n s (e i) • P ∧
        ‖P‖≤1.02*s.registers 114001*gap (e i) := by
  let B:=matrix n s 120001
  let X:=matrix n s 120002
  let W:=matrix n s 120003
  let l:=nodes n s
  let f:=matrixColumn n source gc.memory
  let v : Fin n → ℂ := fun j=> if hj : j.val<m then l (e ⟨j.val,hj⟩) else 0
  have hdiag : B=X*diagonal l*W := diag
  have hinter : B*X=X*diagonal l := by rw [hdiag,Matrix.mul_assoc (X*diagonal l),inv.2,Matrix.mul_one]
  have hp (j : Fin n) (hj : j.val<m) : f j=NLARootAssemblyRetainedInput.col X (e ⟨j.val,hj⟩) := hpre ⟨j.val,hj⟩
  have he (j : Fin n) (hj : j.val<m) : Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℂ) B (f j)=v j • f j := by
    rw [hp j hj]
    apply PiLp.ext
    intro a
    change (B*X) a (e ⟨j.val,hj⟩)=v j*X a (e ⟨j.val,hj⟩)
    rw [hinter,Matrix.mul_diagonal]
    simp [v,hj,mul_comm]
  have hclose : ‖B-A‖<δ/3 := close
  obtain ⟨js,sj,_,_,cond,tri,flag,_⟩ := NLARootAssemblyAdaptedBasis.prefix_of_basis hm gc final certificate B v he
  intro B' X' W' S J T Y Z H
  have shrink : ‖(1/2:ℂ)•H‖≤1 := by
    have cap:=old_compression_bound (trailing n m) A B S J δ hA hclose cond
    change ‖H‖≤1.02*(1+δ/3) at cap
    rw [norm_smul]
    norm_num
    linarith
  have hYZ : Y*Z=1 := by
    change (J*X)*(W*S)=1
    rw [Matrix.mul_assoc,←Matrix.mul_assoc X W S,inv.1,one_mul,js]
  have hZY : Z*Y=1 := by
    change (W*S)*(J*X)=1
    rw [Matrix.mul_assoc,←Matrix.mul_assoc S J X,sj,one_mul,inv.2]
  have hT : T=Y*diagonal l*Z := by
    change J*B*S=(J*X)*diagonal l*(W*S)
    rw [hdiag]; simp only [Matrix.mul_assoc]
  refine ⟨js,sj,cond,hYZ,hZY,hT,old_compression_bound _ A B S J δ hA hclose cond,shrink,tri,?_⟩
  intro i P
  let j := Fin.castLE hm.le i
  have hcol : f j=NLARootAssemblyRetainedInput.col X (e i) := hpre i
  have hy (a : Fin n) (ha : m≤a.val) : Y a (e i)=0 := by
    have hmcol : (J*columns f) a j = (J*X) a (e i) := by
      simp only [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro k _
      change J a k * f j k = _
      rw [hcol]
      rfl
    exact hmcol.symm.trans (flag a j ha i.isLt)
  have hproj : P=J*basisProjector X W (e i)*S := transport X W J S _
  have hcut := hgood i
  refine ⟨hy,?_,?_,?_⟩
  · intro a b ha
    change basisProjector Y Z (e i) a b=0
    rw [basisProjector_apply,hy a ha,zero_mul]
  · rw [hT]
    exact right_action Y Z l (e i) hZY
  · calc
      ‖P‖ = ‖J*basisProjector X W (e i)*S‖ := congrArg _ hproj
      _ ≤ ‖J*basisProjector X W (e i)‖*‖S‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖J‖*‖basisProjector X W (e i)‖)*‖S‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
      _ = (‖S‖*‖J‖)*‖basisProjector X W (e i)‖ := by ring
      _ ≤ 1.02*‖basisProjector X W (e i)‖ := mul_le_mul_of_nonneg_right cond (norm_nonneg _)
      _ ≤ 1.02*(s.registers 114001*gap (e i)) := mul_le_mul_of_nonneg_left hcut (by norm_num)
      _ = _ := by ring

end NLARootAssemblyFirstNonterminal
end
