module


public import SpectralRegularisation.Implementation.RootAssemblyFirstStopWork

@[expose] public section

noncomputable section

namespace NLARootAssemblyFirstNonterminal

open DeterministicSpectralRegularisation Matrix NLARootLiteralFirstSelection
open NLARootAssemblyFirstStop NLARootAssemblyRetainedInput NLARootAssemblyPhysicalChild
open NLARootSeedPhysicalGramVector NLARootSeedGramMatrices NLARootSeedPhysicalGramTriangular
open NLARootSeedPhysicalGramProgram
open scoped Matrix.Norms.L2Operator BigOperators

/-- Spectral projectors, including their off-diagonal part, transform by the
same similarity as the stored matrix. The row used is the ordinary dual row. -/
theorem transport {n : ℕ} (X W J S : CMatrix n) (i : Fin n) :
    basisProjector (J*X) (W*S) i = J*basisProjector X W i*S := by
  ext r c
  simp only [basisProjector_apply,Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  ring

theorem right_action {n : ℕ} (X W : CMatrix n) (v : Fin n → ℂ) (i : Fin n) (hi : W*X=1) :
    basisProjector X W i*(X*diagonal v*W) = v i • basisProjector X W i := by
  have wb : W*(X*diagonal v*W)=diagonal v*W := by
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc,hi,one_mul]
  ext r c
  change (∑ a, basisProjector X W i r a * (X*diagonal v*W) a c) = _
  simp only [basisProjector_apply,mul_assoc,←Finset.mul_sum]
  have wb' : W*(X*(diagonal v*W))=diagonal v*W := by simpa only [Matrix.mul_assoc] using wb
  change X r i * (W*(X*(diagonal v*W))) i c = (v i • basisProjector X W i) r c
  rw [wb',Matrix.diagonal_mul,Matrix.smul_apply,basisProjector_apply,smul_eq_mul];ring

/-- Connect an actual first selector state to the actual Gram execution on the
independent completion of its retained columns. Each full transferred
projector is controlled, including its coupling into the trailing block. -/
theorem retained_after_gram {n m source out : ℕ} (hm : m<n)
    {A : CMatrix n} {δ : ℝ} {seed : Program} {p : NLARootLocalStagePotential.Parameters}
    {s : MachineState} (res : Result n A δ seed p s) (hn : 2≤n) (hA : ‖A‖≤1) (hd : 0<δ)
    (hh : δ<1/2) (e : Fin m ↪ Fin n) (gc : MachineState) (hpc : gc.pc=0)
    (hdim : gc.indices 0=n) (hs : gc.indices 91060=source) (ho : gc.indices 91070=out)
    (hmem : source+2*(n*n)≤out)
    (hlin : LinearIndependent ℂ (matrixColumn n source gc.memory))
    (hpre : ∀ i : Fin m, matrixColumn n source gc.memory (Fin.castLE hm.le i) =
      NLARootAssemblyRetainedInput.col (matrix n s 120002) (e i))
    (hgood : ∀ i : Fin m, scoreWord s (e i) ≤ (s.registers 114001)^2) :
    ∃ ticks final, execute gramProgram ticks gc=some final ∧ Halted gramProgram final ∧
      ticks≤600*(n+1)^3 ∧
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
        ‖P‖≤1.02*s.registers 114001*Real.sqrt (gapWord s (e i)) := by
  let B:=matrix n s 120001
  let X:=matrix n s 120002
  let W:=matrix n s 120003
  let l:=nodes n s
  let f:=matrixColumn n source gc.memory
  let v : Fin n → ℂ := fun j=> if hj : j.val<m then l (e ⟨j.val,hj⟩) else 0
  have hdiag : B=X*diagonal l*W := res.reference.diagonalization
  have hinter : B*X=X*diagonal l := by rw [hdiag,Matrix.mul_assoc (X*diagonal l),res.reference.inverse.2,Matrix.mul_one]
  have hp (j : Fin n) (hj : j.val<m) : f j=NLARootAssemblyRetainedInput.col X (e ⟨j.val,hj⟩) := hpre ⟨j.val,hj⟩
  have he (j : Fin n) (hj : j.val<m) : Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℂ) B (f j)=v j • f j := by
    rw [hp j hj]
    apply PiLp.ext
    intro a
    change (B*X) a (e ⟨j.val,hj⟩)=v j*X a (e ⟨j.val,hj⟩)
    rw [hinter,Matrix.mul_diagonal]
    simp [v,hj,mul_comm]
  have hclose : ‖B-A‖<δ/3 := res.reference.error.trans (by linarith)
  obtain ⟨ticks,final,exc,halt,cost,h⟩ := physical_child hm gc hpc hdim hs ho hmem hlin A B δ hA hh hclose v he
  refine ⟨ticks,final,exc,halt,cost,?_⟩
  intro B' X' W' S J T Y Z H
  obtain ⟨js,sj,_,_,cond,tri,flag,_,child⟩ := h
  have hYZ : Y*Z=1 := by
    change (J*X)*(W*S)=1
    rw [Matrix.mul_assoc,←Matrix.mul_assoc X W S,res.reference.inverse.1,one_mul,js]
  have hZY : Z*Y=1 := by
    change (W*S)*(J*X)=1
    rw [Matrix.mul_assoc,←Matrix.mul_assoc S J X,sj,one_mul,res.reference.inverse.2]
  have hT : T=Y*diagonal l*Z := by
    change J*B*S=(J*X)*diagonal l*(W*S)
    rw [hdiag]; simp only [Matrix.mul_assoc]
  refine ⟨js,sj,cond,hYZ,hZY,hT,old_compression_bound _ A B S J δ hA hclose cond,child,tri,?_⟩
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
  have hcut := (retained_cutoff res hn (e i) (hgood i)).2.2.2.1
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
      _ ≤ 1.02*(s.registers 114001*Real.sqrt (gapWord s (e i))) := mul_le_mul_of_nonneg_left hcut (by norm_num)
      _ = _ := by ring

end NLARootAssemblyFirstNonterminal
end
