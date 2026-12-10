module

public import SpectralRegularisation.Implementation.BrentKungCriticalCallsWork
public import SpectralRegularisation.Implementation.BrentKungCriticalDataWork

@[expose] public section
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace NLABrentKungCriticalPrefix
open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial
 NLABrentKungCriticalProgram NLABrentKungCriticalSetup NLABrentKungCriticalCalls NLABrentKungCriticalData

theorem critical_prefix (radix NF NV fsrc vsrc B : ℕ) (f v : Polynomial ℂ)
 (hf : f.degree<(NF : WithBot ℕ)) (hv : v.degree<(NV : WithBot ℕ))
 (hFB : fsrc+2*NF≤B) (hVB : vsrc+2*NV≤B)
 (initial : MachineState) (hpc : initial.pc=0) (hInputs : Inputs NF NV fsrc vsrc B initial)
 (hFW : ∀ i<NF,readComplex initial.memory fsrc i=f.coeff i)
 (hVW : ∀ i<NV,readComplex initial.memory vsrc i=v.coeff i) :
 ∃ ticks final,execute (criticalProgram radix) ticks initial=some final ∧
 final.pc=address radix 8 ∧ Cache radix NF NV fsrc vsrc B final ∧
 (∀ i<capacity NF NV,readComplex final.memory B i=f.coeff i) ∧
 (∀ i<capacity NF NV,readComplex final.memory (vBase NF NV B) i=v.coeff i) ∧
 (∀ i<capacity NF NV-1,readComplex final.memory (dFBase NF NV B) i=f.derivative.coeff i) ∧
 (∀ i<capacity NF NV-1,readComplex final.memory (dVBase NF NV B) i=v.derivative.coeff i) ∧
 (∀ x,x<B ∨ paddedDFBase NF NV B≤x → final.memory x=initial.memory x) ∧
 (∀ r,31200≤r → final.indices r=initial.indices r) ∧
 (∀ r,32≤r → final.registers r=initial.registers r) ∧
 ticks≤64*capacity NF NV+100 := by
 have capPos : 0<capacity NF NV := by unfold capacity;omega
 have nfCap : NF≤capacity NF NV := by unfold capacity;omega
 have nvCap : NV≤capacity NF NV := by unfold capacity;omega
 have fSupport:=support_mono NF (capacity NF NV) f nfCap hf
 have vSupport:=support_mono NV (capacity NF NV) v nvCap hv
 let a1:=prepared radix 0 1 (geometryAssignments radix) initial
 have e1 : execute (criticalProgram radix) 20 initial=some a1 := by
   exact setup_execution radix 0 1 (geometryAssignments radix) (by decide) rfl initial (by simpa [address] using hpc)
 have c1 : Cache radix NF NV fsrc vsrc B a1:=geometry_cache radix NF NV fsrc vsrc B initial hInputs
 obtain ⟨n1,m1,src1,dst1⟩:=geometry_pad_arguments radix NF NV fsrc vsrc B initial hInputs
 have wF1 : ∀ i<NF,readComplex a1.memory fsrc i=f.coeff i := by
   simpa only [a1,prepared_memory] using hFW
 have wV1 : ∀ i<NV,readComplex a1.memory vsrc i=v.coeff i := by
   simpa only [a1,prepared_memory] using hVW
 obtain ⟨t2,b2,e2,pc2,wF2,m2,i2,r2,cost2⟩ :=
   pad_trace radix 1 2 (capacity NF NV) NF fsrc B (by decide) rfl f hf nfCap
     (Or.inr (Or.inr hFB)) a1 rfl n1 m1 src1 dst1 wF1
 have c2 : Cache radix NF NV fsrc vsrc B b2:=c1.transfer radix NF NV fsrc vsrc B (fun r hr _=>i2 r (by omega))
 have wV2:=read_below_frame a1 b2 vsrc NV B (B+2*capacity NF NV) v wV1 m2 hVB
 have mem1 : ∀ x,x<B ∨ paddedDFBase NF NV B≤x → a1.memory x=initial.memory x := by
   intro x hx;exact congrFun (prepared_memory radix 0 1 (geometryAssignments radix) initial) x
 have mem2:=memory_chain initial a1 b2 B (paddedDFBase NF NV B) B (B+2*capacity NF NV)
   mem1 m2 le_rfl (by unfold paddedDFBase;omega)
 have idx1 (r : ℕ) (hr : 31200≤r) : a1.indices r=initial.indices r :=
   prepared_index radix 0 1 r (geometryAssignments radix) initial (by simp [geometryAssignments,NLANaturalIndexCode.destination];omega)
 have idx2 (r : ℕ) (hr : 31200≤r) : b2.indices r=initial.indices r := (i2 r (by omega)).trans (idx1 r hr)
 have reg2 (r : ℕ) (hr : 32≤r) : b2.registers r=initial.registers r :=
   (r2 r (by omega)).trans (congrFun (prepared_registers radix 0 1 (geometryAssignments radix) initial) r)
 have trace2:=NLAScalarTrialSelector.execute_trans _ 20 t2 initial a1 b2 e1 e2
 let a3:=prepared radix 2 3 padVAssignments b2
 have ea3 : execute (criticalProgram radix) 6 b2=some a3 := by
   exact setup_execution radix 2 3 padVAssignments (by decide) rfl b2 pc2
 have c3a : Cache radix NF NV fsrc vsrc B a3:=c2.transfer radix NF NV fsrc vsrc B (fun r hr _=>prepared_index radix 2 3 r padVAssignments b2 (by simp [padVAssignments,NLANaturalIndexCode.destination];omega))
 obtain ⟨n3,m3,src3,dst3⟩:=padVAssignments_values radix NF NV fsrc vsrc B b2 c2
 have wIn3 : ∀ i<NV,readComplex a3.memory (vsrc) i=v.coeff i := by
   simpa only [a3,prepared_memory] using wV2
 obtain ⟨t4,b4,e4,pc4,wV4,m4,i4,r4,cost4⟩ :=
   pad_trace radix 3 4 (capacity NF NV) NV (vsrc) (vBase NF NV B) (by decide) rfl v hv nvCap
     (Or.inr (Or.inr (by unfold vBase;omega))) a3 rfl n3 m3 src3 dst3 wIn3
 have c4 : Cache radix NF NV fsrc vsrc B b4:=c3a.transfer radix NF NV fsrc vsrc B (fun r hr _=>i4 r (by omega))
 have wF4 : ∀ i<capacity NF NV,readComplex b4.memory (B) i=f.coeff i := by
   apply read_below_frame a3 b4 (B) (capacity NF NV) (vBase NF NV B) ((vBase NF NV B)+2*(capacity NF NV)) f
   · simpa only [a3,prepared_memory] using wF2
   · exact m4
   · simp only [vBase,dFBase,dVBase];omega
 have mem4:=memory_chain initial a3 b4 B (paddedDFBase NF NV B) (vBase NF NV B) ((vBase NF NV B)+2*(capacity NF NV))
   (by intro x hx;rw [show a3.memory=b2.memory from prepared_memory radix 2 3 padVAssignments b2];exact mem2 x hx)
   m4 (by simp only [vBase,dFBase,dVBase];omega) (by simp only [vBase,dFBase,dVBase,paddedDFBase];omega)
 have idx4 (r : ℕ) (hr : 31200≤r) : b4.indices r=initial.indices r :=
   (i4 r (by omega)).trans ((prepared_index radix 2 3 r padVAssignments b2 (by simp [padVAssignments,NLANaturalIndexCode.destination];omega)).trans (idx2 r hr))
 have reg4 (r : ℕ) (hr : 32≤r) : b4.registers r=initial.registers r :=
   (r4 r (by omega)).trans ((congrFun (prepared_registers radix 2 3 padVAssignments b2) r).trans (reg2 r hr))
 have trace4:=NLAScalarTrialSelector.execute_trans _ (20+t2) (6+t4) initial b2 b4 trace2
   (NLAScalarTrialSelector.execute_trans _ 6 t4 b2 a3 b4 ea3 e4)
 let a5:=prepared radix 4 5 derivativeFAssignments b4
 have ea5 : execute (criticalProgram radix) 5 b4=some a5 := by
   exact setup_execution radix 4 5 derivativeFAssignments (by decide) rfl b4 pc4
 have c5a : Cache radix NF NV fsrc vsrc B a5:=c4.transfer radix NF NV fsrc vsrc B (fun r hr _=>prepared_index radix 4 5 r derivativeFAssignments b4 (by simp [derivativeFAssignments,NLANaturalIndexCode.destination];omega))
 obtain ⟨n5,src5,dst5⟩:=derivativeFAssignments_values radix NF NV fsrc vsrc B b4 c4
 have wIn5 : ∀ i<capacity NF NV,readComplex a5.memory (B) i=f.coeff i := by
   simpa only [a5,prepared_memory] using wF4
 obtain ⟨t6,b6,e6,pc6,wDF6,m6,i6,r6,cost6⟩ :=
   derivative_trace radix 5 6 (capacity NF NV) (B) (dFBase NF NV B) (by decide) rfl
     f fSupport (Or.inl (by simp only [vBase,dFBase,dVBase];omega)) a5 rfl n5 src5 dst5 wIn5
 have c6 : Cache radix NF NV fsrc vsrc B b6:=c5a.transfer radix NF NV fsrc vsrc B (fun r hr _=>i6 r (by omega))
 have wF6 : ∀ i<capacity NF NV,readComplex b6.memory (B) i=f.coeff i := by
   apply read_below_frame a5 b6 (B) (capacity NF NV) (dFBase NF NV B) ((dFBase NF NV B)+2*(capacity NF NV-1)) f
   · simpa only [a5,prepared_memory] using wF4
   · exact m6
   · simp only [vBase,dFBase,dVBase];omega
 have wV6 : ∀ i<capacity NF NV,readComplex b6.memory (vBase NF NV B) i=v.coeff i := by
   apply read_below_frame a5 b6 (vBase NF NV B) (capacity NF NV) (dFBase NF NV B) ((dFBase NF NV B)+2*(capacity NF NV-1)) v
   · simpa only [a5,prepared_memory] using wV4
   · exact m6
   · simp only [vBase,dFBase,dVBase];omega
 have mem6:=memory_chain initial a5 b6 B (paddedDFBase NF NV B) (dFBase NF NV B) ((dFBase NF NV B)+2*(capacity NF NV-1))
   (by intro x hx;rw [show a5.memory=b4.memory from prepared_memory radix 4 5 derivativeFAssignments b4];exact mem4 x hx)
   m6 (by simp only [vBase,dFBase,dVBase];omega) (by simp only [vBase,dFBase,dVBase,paddedDFBase];omega)
 have idx6 (r : ℕ) (hr : 31200≤r) : b6.indices r=initial.indices r :=
   (i6 r (by omega)).trans ((prepared_index radix 4 5 r derivativeFAssignments b4 (by simp [derivativeFAssignments,NLANaturalIndexCode.destination];omega)).trans (idx4 r hr))
 have reg6 (r : ℕ) (hr : 32≤r) : b6.registers r=initial.registers r :=
   (r6 r (by omega)).trans ((congrFun (prepared_registers radix 4 5 derivativeFAssignments b4) r).trans (reg4 r hr))
 have trace6:=NLAScalarTrialSelector.execute_trans _ ((20+t2)+(6+t4)) (5+t6) initial b4 b6 trace4
   (NLAScalarTrialSelector.execute_trans _ 5 t6 b4 a5 b6 ea5 e6)
 let a7:=prepared radix 6 7 derivativeVAssignments b6
 have ea7 : execute (criticalProgram radix) 5 b6=some a7 := by
   exact setup_execution radix 6 7 derivativeVAssignments (by decide) rfl b6 pc6
 have c7a : Cache radix NF NV fsrc vsrc B a7:=c6.transfer radix NF NV fsrc vsrc B (fun r hr _=>prepared_index radix 6 7 r derivativeVAssignments b6 (by simp [derivativeVAssignments,NLANaturalIndexCode.destination];omega))
 obtain ⟨n7,src7,dst7⟩:=derivativeVAssignments_values radix NF NV fsrc vsrc B b6 c6
 have wIn7 : ∀ i<capacity NF NV,readComplex a7.memory (vBase NF NV B) i=v.coeff i := by
   simpa only [a7,prepared_memory] using wV6
 obtain ⟨t8,b8,e8,pc8,wDV8,m8,i8,r8,cost8⟩ :=
   derivative_trace radix 7 8 (capacity NF NV) (vBase NF NV B) (dVBase NF NV B) (by decide) rfl
     v vSupport (Or.inl (by simp only [vBase,dFBase,dVBase];omega)) a7 rfl n7 src7 dst7 wIn7
 have c8 : Cache radix NF NV fsrc vsrc B b8:=c7a.transfer radix NF NV fsrc vsrc B (fun r hr _=>i8 r (by omega))
 have wF8 : ∀ i<capacity NF NV,readComplex b8.memory (B) i=f.coeff i := by
   apply read_below_frame a7 b8 (B) (capacity NF NV) (dVBase NF NV B) ((dVBase NF NV B)+2*(capacity NF NV-1)) f
   · simpa only [a7,prepared_memory] using wF6
   · exact m8
   · simp only [vBase,dFBase,dVBase];omega
 have wV8 : ∀ i<capacity NF NV,readComplex b8.memory (vBase NF NV B) i=v.coeff i := by
   apply read_below_frame a7 b8 (vBase NF NV B) (capacity NF NV) (dVBase NF NV B) ((dVBase NF NV B)+2*(capacity NF NV-1)) v
   · simpa only [a7,prepared_memory] using wV6
   · exact m8
   · simp only [vBase,dFBase,dVBase];omega
 have wDF8 : ∀ i<capacity NF NV-1,readComplex b8.memory (dFBase NF NV B) i=f.derivative.coeff i := by
   apply read_below_frame a7 b8 (dFBase NF NV B) (capacity NF NV-1) (dVBase NF NV B) ((dVBase NF NV B)+2*(capacity NF NV-1)) f.derivative
   · simpa only [a7,prepared_memory] using wDF6
   · exact m8
   · simp only [vBase,dFBase,dVBase];omega
 have mem8:=memory_chain initial a7 b8 B (paddedDFBase NF NV B) (dVBase NF NV B) ((dVBase NF NV B)+2*(capacity NF NV-1))
   (by intro x hx;rw [show a7.memory=b6.memory from prepared_memory radix 6 7 derivativeVAssignments b6];exact mem6 x hx)
   m8 (by simp only [vBase,dFBase,dVBase];omega) (by simp only [vBase,dFBase,dVBase,paddedDFBase];omega)
 have idx8 (r : ℕ) (hr : 31200≤r) : b8.indices r=initial.indices r :=
   (i8 r (by omega)).trans ((prepared_index radix 6 7 r derivativeVAssignments b6 (by simp [derivativeVAssignments,NLANaturalIndexCode.destination];omega)).trans (idx6 r hr))
 have reg8 (r : ℕ) (hr : 32≤r) : b8.registers r=initial.registers r :=
   (r8 r (by omega)).trans ((congrFun (prepared_registers radix 6 7 derivativeVAssignments b6) r).trans (reg6 r hr))
 have trace8:=NLAScalarTrialSelector.execute_trans _ (((20+t2)+(6+t4))+(5+t6)) (5+t8) initial b6 b8 trace6
   (NLAScalarTrialSelector.execute_trans _ 5 t8 b6 a7 b8 ea7 e8)
 exact ⟨(((20+t2)+(6+t4))+(5+t6))+(5+t8),b8,trace8,pc8,c8,wF8,wV8,wDF8,wDV8,mem8,idx8,reg8,by omega⟩

end NLABrentKungCriticalPrefix
