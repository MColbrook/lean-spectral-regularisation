module

public import SpectralRegularisation.Implementation.PolynomialExpStateWork

@[expose] public section

noncomputable section
set_option maxRecDepth 8192
namespace NLAPolynomialExpProductPrefix
open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial
open NLAPolynomialExpProgram NLAPolynomialExpSetup NLAPolynomialExpLayout NLAPolynomialExpState
open NLAPolynomialExpPrimitiveCalls NLAPolynomialExpNonlinearCalls

theorem product_prefix_execution (k d B j : ℕ) (hk : 2≤k) (f c : Polynomial ℂ)
    (hf : f.degree<((2^d:ℕ):WithBot ℕ)) (hc : c.degree<((2^d:ℕ):WithBot ℕ))
    (s : MachineState) (hpc : s.pc=address k 19) (hData : RoundData k d B s) (hCounter : s.indices 5019=j)
    (hF : ∀ i<2^d, readComplex s.memory (currentBase (2^d) B) i=f.coeff i)
    (hC : ∀ i<2^d, readComplex s.memory (logBase (2^d) B) i=c.coeff i) :
    ∃ ticks final, execute (rootProgram k) ticks s=some final ∧ final.pc=address k 9 ∧
      ticks≤NLAToomRootExecution.rootClock k (2^d)+19*(2^d)+46 ∧ final.indices 5019=j+1 ∧
      (∀ i<2^d, readComplex final.memory (currentBase (2^d) B) i=(NLANewtonReciprocal.truncate (2^d) (f*c)).coeff i) ∧
      (∀ z, z<currentBase (2^d) B ∨ workspaceEnd k (2^d) B≤z → final.memory z=s.memory z) ∧
      (∀ r, 5000≤r → r≤5020 → r≠5019 → final.indices r=s.indices r) ∧
      (∀ r, 5050≤r → final.indices r=s.indices r) ∧ (∀ r, 32≤r → final.registers r=s.registers r) := by
  let P := 2^d
  let F := currentBase P B
  let H := logBase P B
  let R := productBase P B
  have hP : 0<P := pow_pos (by decide) _
  have hOrder := layout_order k P B
  have hFBefore : F+2*P≤R := by dsimp [F,R,currentBase,productBase];omega
  have hHBefore : H+2*P≤R := hOrder.2.2.1.le
  have hFBeforeR : F≤R := by omega
  have hLworkEnd : logWorkspace k P B≤workspaceEnd k P B := by
    dsimp [logWorkspace,workspaceEnd]
    have hMul := Nat.mul_le_mul_right P (show 67*k+10≤201*k+28 by omega)
    omega
  let a := prepared k 19 20 productAssignments s
  have heA : execute (rootProgram k) 9 s=some a := setup_execution k 19 20 productAssignments (by decide) rfl s hpc
  have hmA : a.memory=s.memory := setup_memory k 19 20 productAssignments s
  have hiA (r : ℕ) (hLo : 5000≤r) (hHi : r≤5020) : a.indices r=s.indices r := by
    apply setup_index
    simp [productAssignments,NLANaturalIndexCode.destination]
    omega
  have hv := product_values {s with pc := 0} (hData.twice.trans (congrArg (2*·) hData.capacity.symm))
  have hScratch : a.indices 18=R+4*P := by
    change (NLANaturalIndexCode.run productAssignments {s with pc := 0}).indices 18=productBase (2^d) B+4*(2^d)
    simpa only [hData.productPointer,hData.capacity] using hv.2.2.2.2.2
  obtain ⟨tm,product,heM,hpcM,htM,hwM,hmM,hiM,hrM⟩ :=
    product_execution k P F H R hk hP f c hf hc hFBefore hHBefore a rfl
      (hv.1.trans hData.capacity) (hv.2.2.1.trans hData.currentPointer)
      (hv.2.2.2.1.trans hData.logPointer) (hv.2.2.2.2.1.trans hData.productPointer) hScratch
      (by simpa only [hmA] using hF) (by simpa only [hmA] using hC)
  have hiProduct (r : ℕ) (hLo : 5000≤r) (hHi : r≤5020) : product.indices r=s.indices r :=
    (hiM r (by omega)).trans (hiA r hLo hHi)
  let pa := prepared k 21 22 padAssignments product
  have hePA : execute (rootProgram k) 6 product=some pa :=
    setup_execution k 21 22 padAssignments (by decide) rfl product hpcM
  have hmPA : pa.memory=product.memory := setup_memory k 21 22 padAssignments product
  have hiPA (r : ℕ) (hLo : 5000≤r) (hHi : r≤5020) : pa.indices r=s.indices r := by
    have hx : pa.indices r=product.indices r := by
      apply setup_index
      simp [padAssignments,NLANaturalIndexCode.destination]
      omega
    exact hx.trans (hiProduct r hLo hHi)
  have hvPA := round_values {product with pc := 0}
  have hPACount : pa.indices 0=P := hvPA.2.2.2.2.2.2.2.2.2.2.1.trans
    ((hiProduct 5010 (by decide) (by decide)).trans hData.capacity)
  have hPAPrefix : pa.indices 1=P := hvPA.2.2.2.2.2.2.2.2.2.2.2.1.trans
    ((hiProduct 5010 (by decide) (by decide)).trans hData.capacity)
  have hPASource : pa.indices 16=R := hvPA.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
    ((hiProduct 5016 (by decide) (by decide)).trans hData.productPointer)
  have hPAOutput : pa.indices 17=F := hvPA.2.2.2.2.2.2.2.2.2.2.2.2.2.trans
    ((hiProduct 5014 (by decide) (by decide)).trans hData.currentPointer)
  obtain ⟨tp,padded,heP,hpcP,htP,hCountP,hwP,hmP,hiP,hrP⟩ :=
    pad_execution k 22 23 P P R F (by decide) rfl (f*c) le_rfl (Or.inl hFBefore) pa rfl
      hPACount hPAPrefix hPASource hPAOutput
      (by intro i hi;rw [hmPA];exact hwM i (by omega))
  have hiPadded (r : ℕ) (hLo : 5000≤r) (hHi : r≤5020) : padded.indices r=s.indices r :=
    (hiP r (by omega)).trans (hiPA r hLo hHi)
  let final := prepared k 23 9 advanceAssignments padded
  have heAdvance : execute (rootProgram k) 2 padded=some final :=
    setup_execution k 23 9 advanceAssignments (by decide) rfl padded hpcP
  have hmFinal : final.memory=padded.memory := setup_memory k 23 9 advanceAssignments padded
  have hCountFinal : final.indices 5019=j+1 := by
    have hvFinal := (small_values {padded with pc := 0}).2.2.2.2.1
    exact hvFinal.trans (by rw [hiPadded 5019 (by decide) (by decide),hiPadded 5020 (by decide) (by decide),hCounter,hData.one])
  refine ⟨9+(tm+(6+(tp+2))),final,?_,rfl,?_,hCountFinal,?_,?_,?_,?_,?_⟩
  · rw [execute_add,heA,Option.bind_some,execute_add,heM,Option.bind_some,
      execute_add,hePA,Option.bind_some,execute_add,heP,Option.bind_some,heAdvance]
  · change 9+(tm+(6+(tp+2)))≤NLAToomRootExecution.rootClock k P+19*P+46
    omega
  · simpa only [hmFinal] using hwP
  · intro z hz
    change z<F ∨ workspaceEnd k P B≤z at hz
    have hOut : z<F ∨ F+2*P≤z := by
      rcases hz with hz|hz
      · exact Or.inl hz
      · exact Or.inr ((logarithm_before_workspace k P B).1.trans (hLworkEnd.trans hz))
    have hProd : z<R ∨ R+4*P+NLAToomRootExecution.scratchWords k P≤z := by
      rw [product_end_eq]
      exact hz.elim (fun hz => Or.inl (hz.trans_le hFBeforeR)) (fun hz => Or.inr (hLworkEnd.trans hz))
    exact (congrFun hmFinal z).trans ((hmP z hOut).trans ((congrFun hmPA z).trans ((hmM z hProd).trans (congrFun hmA z))))
  · intro r hLo hHi hCounterNe
    exact (setup_data_frame k 23 9 advanceAssignments padded (by simp) r hLo hHi hCounterNe).trans (hiPadded r hLo hHi)
  · intro r hr
    exact (setup_high_frame k 23 9 advanceAssignments padded (by simp) r hr).trans
      ((hiP r (by omega)).trans ((setup_high_frame k 21 22 padAssignments product (by simp) r hr).trans
      ((hiM r (by omega)).trans (setup_high_frame k 19 20 productAssignments s (by simp) r hr))))
  · intro r hr
    exact (congrFun (setup_registers k 23 9 advanceAssignments padded) r).trans
      ((hrP r (by omega)).trans ((congrFun (setup_registers k 21 22 padAssignments product) r).trans
      ((hrM r hr).trans (congrFun (setup_registers k 19 20 productAssignments s) r))))

end NLAPolynomialExpProductPrefix
