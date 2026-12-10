module

public import SpectralRegularisation.Implementation.BrentKungCriticalSetupWork

@[expose] public section

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace NLABrentKungCriticalCalls
open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial
 NLABrentKungCriticalProgram NLABrentKungCriticalSetup

theorem pad_trace (radix b next P m source destination : ℕ) (hb : b<19)
 (hBlock : block radix b=call radix b next NLAPolynomialPadCopy.padCopyProgram)
 (p : Polynomial ℂ) (hp : p.degree<(m : WithBot ℕ)) (hm : m≤P)
 (hSep : m=0 ∨ destination+2*P≤source ∨ source+2*m≤destination)
 (s : MachineState) (hpc : s.pc=address radix b)
 (hP : s.indices 0=P) (hM : s.indices 1=m) (hS : s.indices 16=source)
 (hD : s.indices 17=destination)
 (hWords : ∀ i<m,readComplex s.memory source i=p.coeff i) :
 ∃ ticks final,execute (criticalProgram radix) ticks s=some final ∧
 final.pc=address radix next ∧
 (∀ i<P,readComplex final.memory destination i=p.coeff i) ∧
 (∀ x,x<destination ∨ destination+2*P≤x → final.memory x=s.memory x) ∧
 (∀ r,34≤r → final.indices r=s.indices r) ∧
 (∀ r,1≤r → final.registers r=s.registers r) ∧ ticks≤19*P+28 := by
 obtain ⟨t,result,he,hh,hpcFinal,hOutput,ht⟩ :=
   NLAPolynomialPadCopy.padCopyProgram_correct P m source destination p hm hSep
     {s with pc:=0} rfl hP hM hS hD hWords
 refine ⟨t+1,callResult radix b next result,
   execute_call radix b next NLAPolynomialPadCopy.padCopyProgram hb hBlock s result hpc t he hh,
   rfl,?_,hOutput.memory,hOutput.indices,hOutput.registers,by omega⟩
 intro i hi
 change readComplex result.memory destination i=p.coeff i
 simpa only [NLANewtonReciprocal.truncate_eq_self m p hp] using hOutput.coefficients i hi

theorem derivative_trace (radix b next N source output : ℕ) (hb : b<19)
 (hBlock : block radix b=call radix b next NLAPolynomialDerivativeMachine.derivativeProgram)
 (p : Polynomial ℂ) (hp : p.degree<(N : WithBot ℕ))
 (hSep : source+2*N≤output ∨ output+2*(N-1)≤source)
 (s : MachineState) (hpc : s.pc=address radix b)
 (hN : s.indices 0=N) (hSource : s.indices 15=source) (hOutput : s.indices 16=output)
 (hWords : ∀ i<N,readComplex s.memory source i=p.coeff i) :
 ∃ ticks final,execute (criticalProgram radix) ticks s=some final ∧
 final.pc=address radix next ∧
 (∀ i<N-1,readComplex final.memory output i=p.derivative.coeff i) ∧
 (∀ x,x<output ∨ output+2*(N-1)≤x → final.memory x=s.memory x) ∧
 (∀ r,7≤r → final.indices r=s.indices r) ∧
 (∀ r,3≤r → final.registers r=s.registers r) ∧ ticks≤13*(N-1)+9 := by
 obtain ⟨hDegree,t,result,he,hh,hpcFinal,ht,hCount,hw,hm,hi,hr⟩ :=
   NLAPolynomialDerivativeProgram.derivativeProgram_polynomial_correct N source output p hp hSep
     {s with pc:=0} rfl hN hSource hOutput hWords
 exact ⟨t+1,callResult radix b next result,
   execute_call radix b next NLAPolynomialDerivativeMachine.derivativeProgram hb hBlock s result hpc t he hh,
   rfl,hw,hm,hi,hr,by omega⟩

def scalarReady (s : MachineState) : MachineState :=
 {s with pc:=2,registers:=Function.update (Function.update s.registers 8 (-1)) 9 0}

theorem scale_literal_trace (radix : ℕ) (s : MachineState) (hpc : s.pc=address radix 13) :
 execute (criticalProgram radix) 3 s=some (callResult radix 13 14 (scalarReady {s with pc:=0})) := by
 have he : execute scaleLiterals 2 {s with pc:=0}=some (scalarReady {s with pc:=0}) := by
   simp [execute,step,scaleLiterals,scalarReady]
 have hh : Halted scaleLiterals (scalarReady {s with pc:=0}) := by
   simp [Halted,scaleLiterals,scalarReady]
 exact execute_call radix 13 14 scaleLiterals (by decide) rfl s _ hpc 2 he hh

theorem scalarReady_value (s : MachineState) : leadingValue (scalarReady s)=(-1:ℂ) := by
 apply Complex.ext <;> simp [leadingValue,scalarReady]
theorem scalarReady_frames (s : MachineState) :
 (scalarReady s).memory=s.memory ∧ (scalarReady s).indices=s.indices ∧
 (∀ r,10≤r → (scalarReady s).registers r=s.registers r) := by
 refine ⟨rfl,rfl,?_⟩
 intro r hr
 simp [scalarReady,Function.update_of_ne (by omega : r≠8),Function.update_of_ne (by omega : r≠9)]

theorem scale_minus_trace (radix N source : ℕ) (p : Polynomial ℂ)
 (hp : p.degree<(N : WithBot ℕ)) (s : MachineState) (hpc : s.pc=address radix 14)
 (hSource : s.indices 15=source) (hCount : s.indices 16=N)
 (hScalar : leadingValue s=(-1:ℂ))
 (hWords : ∀ i<N,readComplex s.memory source i=p.coeff i) :
 ∃ final,execute (criticalProgram radix) (18*N+8) s=some final ∧
 final.pc=address radix 15 ∧
 (∀ i<N,readComplex final.memory source i=(-p).coeff i) ∧
 (∀ x,x<source ∨ source+2*N≤x → final.memory x=s.memory x) ∧
 (∀ r,7≤r → final.indices r=s.indices r) ∧
 (∀ r,8≤r → final.registers r=s.registers r) := by
 obtain ⟨result,he,hh,hpcFinal,hCountFinal,hPointer,hCounter,hScalarFinal,hw,hDegree,hRecovery,hm,hi,hr,hOldN,hOldD⟩ :=
   NLAComplexPolynomialScale.scaleProgram_correct N source p (-1) {s with pc:=0}
     rfl hSource hCount hScalar (Or.inr (by norm_num)) hp hWords
 refine ⟨callResult radix 14 15 result,
   execute_call radix 14 15 NLAComplexPolynomialScale.scaleProgram (by decide) rfl s result hpc
     (18*N+7) he hh,rfl,?_,hm,hi,hr⟩
 have hPoly : NLAComplexPolynomialScale.scaledPolynomial p (-1)=-p := by
   simp [NLAComplexPolynomialScale.scaledPolynomial]
 change ∀ i<N,readComplex result.memory source i=(-p).coeff i
 simpa only [hPoly] using hw

theorem row_critical_trace (radix P fbase vbase dfbase dvbase output : ℕ)
 (hk : 2≤radix) (hP : 0<P)
 (hF : fbase+2*P≤output) (hV : vbase+2*P≤output)
 (hDF : dfbase+2*P≤output) (hDV : dvbase+2*P≤output)
 (f v : Polynomial ℂ) (hf : f.degree<(P : WithBot ℕ)) (hv : v.degree<(P : WithBot ℕ))
 (s : MachineState) (hpc : s.pc=address radix 16)
 (hCount : s.indices 1100=P) (hA : s.indices 1101=dfbase) (hB : s.indices 1102=fbase)
 (hC : s.indices 1103=vbase) (hD : s.indices 1104=dvbase) (hO : s.indices 1105=output)
 (hFWords : ∀ i<P,readComplex s.memory fbase i=f.coeff i)
 (hVWords : ∀ i<P,readComplex s.memory vbase i=v.coeff i)
 (hDFWords : ∀ i<P,readComplex s.memory dfbase i=f.derivative.coeff i)
 (hDVWords : ∀ i<P,readComplex s.memory dvbase i=(-v.derivative).coeff i) :
 ∃ ticks final,execute (criticalProgram radix) ticks s=some final ∧
 final.pc=address radix 17 ∧
 (∀ i<2*P-1,readComplex final.memory output i=(f.derivative*v-f*v.derivative).coeff i) ∧
 (∀ x,x<output ∨ output+2*((4+67*radix)*P)≤x → final.memory x=s.memory x) ∧
 (∀ r,31000≤r → final.indices r=s.indices r) ∧
 (∀ r,32≤r → final.registers r=s.registers r) ∧
 ticks≤2*NLAToomRootExecution.rootClock radix P+22*(2*P-1)+35 := by
 have hdf : f.derivative.degree<(P : WithBot ℕ) :=
   lt_of_lt_of_le (NLAPolynomialDerivativeProgram.derivative_degree_lt P f hf) (by exact_mod_cast Nat.sub_le P 1)
 have hdv : (-v.derivative).degree<(P : WithBot ℕ) := by
   rw [Polynomial.degree_neg]
   exact lt_of_lt_of_le (NLAPolynomialDerivativeProgram.derivative_degree_lt P v hv) (by exact_mod_cast Nat.sub_le P 1)
 obtain ⟨t,result,he,hh,hpcFinal,hStride,hw,hm,hi,hr,ht⟩ :=
   NLAToomPolynomialRowMachine.concreteRowProgram_correct radix hk P dfbase fbase vbase dvbase output hP
     hDF hF hV hDV f.derivative f v (-v.derivative) hdf hf hv hdv {s with pc:=0} rfl
     hCount hA hB hC hD hO hDFWords hFWords hVWords hDVWords
 refine ⟨t+1,callResult radix 16 17 result,
   execute_call radix 16 17 (NLAToomPolynomialRowMachine.concreteRowProgram radix)
     (by decide) rfl s result hpc t he hh,rfl,?_,hm,?_,hr,by omega⟩
 · change ∀ i<2*P-1,readComplex result.memory output i=(f.derivative*v-f*v.derivative).coeff i
   simpa only [mul_neg,sub_eq_add_neg] using hw
 · intro r hR;exact hi r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end NLABrentKungCriticalCalls
