module

public import SpectralRegularisation.Implementation.BrentKungLaurentRowSetupWork

@[expose] public section

noncomputable section
namespace NLABrentKungLaurentRowCalls
open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial
  NLABrentKungLaurentRowProgram NLABrentKungLaurentRowSetup

theorem modular_trace (radix e qbase mbase dbase B : ℕ) (hk : 2≤radix) (he : 0<e)
    (hQBefore : qbase+2*e≤B) (hMBefore : mbase+2*(e+1)≤B) (hDBefore : dbase+2*e≤B)
    (q M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e) (hq : q.degree<(e : WithBot ℕ))
    (s : MachineState) (hpc : s.pc=address radix 1)
    (hE : s.indices 2500=e) (hD : s.indices 2501=dbase) (hQ : s.indices 2502=qbase)
    (hModulus : s.indices 2503=mbase) (hOut : s.indices 2504=B)
    (hWork : s.indices 2505=modularWorkspace e B)
    (hDWords : ∀ i<e,readComplex s.memory dbase i=(derivative M).coeff i)
    (hQWords : ∀ i<e,readComplex s.memory qbase i=q.coeff i)
    (hMWords : ∀ i<e+1,readComplex s.memory mbase i=M.coeff i) :
    ∃ ticks final,execute (rowProgram radix) ticks s=some final ∧ final.pc=address radix 2 ∧
      (∀ i<e,readComplex final.memory B i=((derivative M*q)%M).coeff i) ∧
      (∀ x,(x<B ∨ reversedBase radix e B≤x) → final.memory x=s.memory x) ∧
      (∀ r,2560≤r → final.indices r=s.indices r) ∧
      (∀ r,32≤r → final.registers r=s.registers r) ∧
      ticks≤NLABrentKungModularProductProgram.productClock radix e+1 := by
  have hLow : B≤modularWorkspace e B := by unfold modularWorkspace;omega
  have hDerivative : (derivative M).degree<(e : WithBot ℕ) := by
    simpa only [degree_eq_natDegree hM.ne_zero,hDegree] using degree_derivative_lt hM.ne_zero
  obtain ⟨t,result,hRun,hHalt,hPc,hClock,hCount,hDestination,hEnd,hWords,hMemory,hIndices,hRegisters⟩ :=
    NLABrentKungModularProductExecution.modularProductProgram_correct radix e dbase qbase mbase B
      (modularWorkspace e B) hk he (hDBefore.trans hLow) (hQBefore.trans hLow) (hMBefore.trans hLow)
      (by unfold modularWorkspace;omega) (derivative M) q M hM hDegree hDerivative hq
      {s with pc := 0} rfl hE hD hQ hModulus hOut hWork hDWords hQWords hMWords
  refine ⟨t+1,returned radix 1 result,
    execute_call radix 1 (NLABrentKungModularProductProgram.modularProductProgram radix)
      (by decide) rfl s result hpc t hRun hHalt,rfl,hWords,?_,hIndices,hRegisters,by omega⟩
  intro x hx
  apply hMemory x
  · rcases hx with h|h
    · exact Or.inl h
    · exact Or.inr ((modular_before_reversed radix e B).trans h)
  · rcases hx with h|h
    · exact Or.inl (h.trans_le hLow)
    · exact Or.inr h

theorem reverse_trace (radix e B : ℕ) (he : 0<e) (A : Polynomial ℂ)
    (hA : A.degree<(e : WithBot ℕ)) (s : MachineState) (hpc : s.pc=address radix 3)
    (hCount : s.indices 0=e) (hSource : s.indices 15=B) (hOutput : s.indices 16=reversedBase radix e B)
    (hWords : ∀ i<e,readComplex s.memory B i=A.coeff i) :
    ∃ final,execute (rowProgram radix) (11*e+8) s=some final ∧ final.pc=address radix 4 ∧
      (∀ i<e,readComplex final.memory (reversedBase radix e B) i=(reflect (e-1) A).coeff i) ∧
      (∀ x,(x<reversedBase radix e B ∨ reversedBase radix e B+2*e≤x) → final.memory x=s.memory x) ∧
      (∀ r,7≤r → final.indices r=s.indices r) ∧
      (∀ r,2≤r → final.registers r=s.registers r) := by
  have hBefore : B+2*e≤reversedBase radix e B := modular_before_reversed radix e B
  have hDisjoint : Disjoint (Set.Ico B (B+2*e))
      (Set.Ico (reversedBase radix e B) (reversedBase radix e B+2*e)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    simp only [Set.mem_Ico] at hx hy
    omega
  obtain ⟨result,hRun,hHalt,hPc,hOut⟩ :=
    NLAPolynomialReverseMachine.reverseProgram_correct e B (reversedBase radix e B) A
      {s with pc := 0} hDisjoint rfl hCount hSource hOutput hWords
  refine ⟨returned radix 3 result,?_,rfl,?_,hOut.memory,hOut.indices,hOut.registers⟩
  · simpa only [Nat.add_assoc] using execute_call radix 3 NLAPolynomialReverseMachine.reverseProgram
      (by decide) rfl s result hpc (11*e+7) hRun hHalt
  · intro i hi
    have h := hOut.coefficients i hi
    rw [NLANewtonReciprocal.truncate_eq_self e _ (NLANewtonDivisionAlgebra.reflect_support e A he hA)] at h
    exact h

theorem pad_trace (radix e P R F : ℕ) (hP : e≤P) (hBefore : R+2*e≤F)
    (A : Polynomial ℂ) (hA : A.degree<(e : WithBot ℕ))
    (s : MachineState) (hpc : s.pc=address radix 5)
    (hCount : s.indices 0=P) (hPrefix : s.indices 1=e) (hSource : s.indices 16=R) (hOutput : s.indices 17=F)
    (hWords : ∀ i<e,readComplex s.memory R i=A.coeff i) :
    ∃ ticks final,execute (rowProgram radix) ticks s=some final ∧ final.pc=address radix 6 ∧
      (∀ i<P,readComplex final.memory F i=A.coeff i) ∧
      (∀ x,(x<F ∨ F+2*P≤x) → final.memory x=s.memory x) ∧
      (∀ r,34≤r → final.indices r=s.indices r) ∧
      (∀ r,1≤r → final.registers r=s.registers r) ∧ ticks≤19*P+28 := by
  obtain ⟨t,result,hRun,hHalt,hPc,hOut,hClock⟩ :=
    NLAPolynomialPadCopy.padCopyProgram_correct P e R F A hP (Or.inr (Or.inr hBefore))
      {s with pc := 0} rfl hCount hPrefix hSource hOutput hWords
  refine ⟨t+1,returned radix 5 result,
    execute_call radix 5 NLAPolynomialPadCopy.padCopyProgram (by decide) rfl s result hpc t hRun hHalt,
    rfl,?_,hOut.memory,hOut.indices,hOut.registers,by omega⟩
  intro i hi
  have h := hOut.coefficients i hi
  rw [NLANewtonReciprocal.truncate_eq_self e A hA] at h
  exact h

theorem product_trace (radix P a b output : ℕ) (hk : 2≤radix) (hP : 0<P)
    (hA : a+2*P≤output) (hB : b+2*P≤output) (p q : Polynomial ℂ)
    (hp : p.degree<(P : WithBot ℕ)) (hq : q.degree<(P : WithBot ℕ))
    (s : MachineState) (hpc : s.pc=address radix 7)
    (hCount : s.indices 0=P) (hLeft : s.indices 15=a) (hRight : s.indices 16=b)
    (hOutput : s.indices 17=output) (hScratch : s.indices 18=output+4*P)
    (hPWords : ∀ i<P,readComplex s.memory a i=p.coeff i)
    (hQWords : ∀ i<P,readComplex s.memory b i=q.coeff i) :
    ∃ ticks final,execute (rowProgram radix) ticks s=some final ∧ final.pc=address radix 8 ∧
      (∀ i<2*P-1,readComplex final.memory output i=(p*q).coeff i) ∧
      (∀ x,(x<output ∨ output+4*P+NLAToomRootExecution.scratchWords radix P≤x) → final.memory x=s.memory x) ∧
      (∀ r,1024≤r → final.indices r=s.indices r) ∧
      (∀ r,32≤r → final.registers r=s.registers r) ∧ ticks≤NLAToomRootExecution.rootClock radix P+1 := by
  obtain ⟨t,result,hRun,hHalt,hPc,hWords,hMemory,hIndices,hRegisters,hClock⟩ :=
    NLAToomRootExecution.root_execution radix P a b output hk hP p q hp hq (Or.inl hA) (Or.inl hB)
      {s with pc := 0} rfl hCount hLeft hRight hOutput hScratch hPWords hQWords
  refine ⟨t+1,returned radix 7 result,
    execute_call radix 7 (NLAToomRootProgram.rootProgram radix) (by decide) rfl s result hpc t hRun hHalt,
    rfl,hWords,hMemory,hIndices,hRegisters,by omega⟩

theorem crop_trace (radix e source output : ℕ) (hBefore : output+2*e≤source)
    (p : Polynomial ℂ) (s : MachineState) (hpc : s.pc=address radix 9)
    (hCount : s.indices 0=e) (hPrefix : s.indices 1=e) (hSource : s.indices 16=source)
    (hOutput : s.indices 17=output) (hWords : ∀ i<e,readComplex s.memory source i=p.coeff i) :
    ∃ ticks final,execute (rowProgram radix) ticks s=some final ∧ final.pc=address radix 10 ∧
      (∀ i<e,readComplex final.memory output i=p.coeff i) ∧
      (∀ x,(x<output ∨ output+2*e≤x) → final.memory x=s.memory x) ∧
      (∀ r,34≤r → final.indices r=s.indices r) ∧
      (∀ r,1≤r → final.registers r=s.registers r) ∧ ticks≤19*e+28 := by
  obtain ⟨t,result,hRun,hHalt,hPc,hOut,hClock⟩ :=
    NLAPolynomialPadCopy.padCopyProgram_correct e e source output p le_rfl (Or.inr (Or.inl hBefore))
      {s with pc := 0} rfl hCount hPrefix hSource hOutput hWords
  refine ⟨t+1,returned radix 9 result,
    execute_call radix 9 NLAPolynomialPadCopy.padCopyProgram (by decide) rfl s result hpc t hRun hHalt,
    rfl,?_,hOut.memory,hOut.indices,hOut.registers,by omega⟩
  intro i hi
  exact (hOut.coefficients i hi).trans (NLANewtonReciprocal.truncate_coeff_below e p i hi)

end NLABrentKungLaurentRowCalls
