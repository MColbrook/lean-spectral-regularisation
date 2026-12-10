module

public import SpectralRegularisation.Implementation.BrentKungCriticalPrefixWork
public import SpectralRegularisation.Implementation.BrentKungCriticalSuffixWork

@[expose] public section
noncomputable section
namespace NLABrentKungCriticalExecution
open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial
 NLABrentKungCriticalProgram NLABrentKungCriticalSetup NLABrentKungCriticalData

theorem criticalProgram_correct (radix NF NV fsrc vsrc B : ℕ) (hk : 2≤radix)
 (f v : Polynomial ℂ) (hf : f.degree<(NF : WithBot ℕ)) (hv : v.degree<(NV : WithBot ℕ))
 (hFB : fsrc+2*NF≤B) (hVB : vsrc+2*NV≤B)
 (initial : MachineState) (hpc : initial.pc=0) (hInputs : Inputs NF NV fsrc vsrc B initial)
 (hFW : ∀ i<NF,readComplex initial.memory fsrc i=f.coeff i)
 (hVW : ∀ i<NV,readComplex initial.memory vsrc i=v.coeff i) :
 ∃ ticks final,execute (criticalProgram radix) ticks initial=some final ∧ Halted (criticalProgram radix) final ∧
 final.pc=address radix 18 ∧ ticks≤criticalClock radix NF NV ∧
 final.indices 0=2*capacity NF NV-1 ∧ 0<final.indices 0 ∧
 final.indices 16=outputBase NF NV B ∧ final.indices 17=workspaceEnd radix NF NV B ∧
 (∀ i<2*capacity NF NV-1,readComplex final.memory (outputBase NF NV B) i=
   (f.derivative*v-f*v.derivative).coeff i) ∧
 (f.derivative*v-f*v.derivative).degree<((2*capacity NF NV-1 : ℕ) : WithBot ℕ) ∧
 (∀ i<NF,readComplex final.memory fsrc i=f.coeff i) ∧
 (∀ i<NV,readComplex final.memory vsrc i=v.coeff i) ∧
 (∀ x,x<B ∨ workspaceEnd radix NF NV B≤x → final.memory x=initial.memory x) ∧
 (∀ r,31200≤r → final.indices r=initial.indices r) ∧
 (∀ r,32≤r → final.registers r=initial.registers r) := by
 have capPos : 0<capacity NF NV := by unfold capacity;omega
 have hfP:=support_mono NF (capacity NF NV) f (by unfold capacity;omega) hf
 have hvP:=support_mono NV (capacity NF NV) v (by unfold capacity;omega) hv
 obtain ⟨t1,middle,e1,pc1,c1,wF,wV,wDF,wDV,m1,i1,r1,cost1⟩:=
   NLABrentKungCriticalPrefix.critical_prefix radix NF NV fsrc vsrc B f v hf hv hFB hVB initial hpc hInputs hFW hVW
 obtain ⟨t2,final,e2,hh,pc2,n2,out2,end2,w2,m2,i2,r2,cost2⟩:=
   NLABrentKungCriticalSuffix.critical_suffix radix NF NV fsrc vsrc B hk f v hfP hvP middle pc1 c1 wF wV wDF wDV
 have hLower : B≤paddedDFBase NF NV B := by unfold paddedDFBase;omega
 have hUpper : paddedDFBase NF NV B≤workspaceEnd radix NF NV B := by
   simp only [paddedDFBase,workspaceEnd,outputBase];omega
 have hMem : ∀ x,x<B ∨ workspaceEnd radix NF NV B≤x → final.memory x=initial.memory x := by
   intro x hx
   exact (m2 x (by rcases hx with h|h;exact Or.inl (by omega);exact Or.inr h)).trans
     (m1 x (by rcases hx with h|h;exact Or.inl h;exact Or.inr (by omega)))
 refine ⟨t1+t2,final,NLAScalarTrialSelector.execute_trans _ t1 t2 initial middle final e1 e2,
   hh,pc2,?_,n2,by rw [n2];omega,out2,end2,w2,critical_support (capacity NF NV) f v hfP hvP,
   read_below_frame initial final fsrc NF B (workspaceEnd radix NF NV B) f hFW hMem hFB,
   read_below_frame initial final vsrc NV B (workspaceEnd radix NF NV B) v hVW hMem hVB,
   hMem,?_,?_⟩
 · unfold criticalClock;omega
 · intro r hr;exact (i2 r hr).trans (i1 r hr)
 · intro r hr;exact (r2 r hr).trans (r1 r hr)

end NLABrentKungCriticalExecution
