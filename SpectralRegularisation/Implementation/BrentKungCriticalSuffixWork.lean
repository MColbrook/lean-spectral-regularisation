module

public import SpectralRegularisation.Implementation.BrentKungCriticalCallsWork
public import SpectralRegularisation.Implementation.BrentKungCriticalDataWork

@[expose] public section
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace NLABrentKungCriticalSuffix
open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial
 NLABrentKungCriticalProgram NLABrentKungCriticalSetup NLABrentKungCriticalCalls NLABrentKungCriticalData

theorem critical_suffix (radix NF NV fsrc vsrc B : ℕ) (hk : 2≤radix) (f v : Polynomial ℂ)
 (hf : f.degree<(capacity NF NV : WithBot ℕ)) (hv : v.degree<(capacity NF NV : WithBot ℕ))
 (initial : MachineState) (hpc : initial.pc=address radix 8)
 (hCache : Cache radix NF NV fsrc vsrc B initial)
 (hF : ∀ i<capacity NF NV,readComplex initial.memory B i=f.coeff i)
 (hV : ∀ i<capacity NF NV,readComplex initial.memory (vBase NF NV B) i=v.coeff i)
 (hDF : ∀ i<capacity NF NV-1,readComplex initial.memory (dFBase NF NV B) i=f.derivative.coeff i)
 (hDV : ∀ i<capacity NF NV-1,readComplex initial.memory (dVBase NF NV B) i=v.derivative.coeff i) :
 ∃ ticks final,execute (criticalProgram radix) ticks initial=some final ∧ Halted (criticalProgram radix) final ∧
 final.pc=address radix 18 ∧ final.indices 0=2*capacity NF NV-1 ∧
 final.indices 16=outputBase NF NV B ∧ final.indices 17=workspaceEnd radix NF NV B ∧
 (∀ i<2*capacity NF NV-1,readComplex final.memory (outputBase NF NV B) i=
   (f.derivative*v-f*v.derivative).coeff i) ∧
 (∀ x,x<paddedDFBase NF NV B ∨ workspaceEnd radix NF NV B≤x → final.memory x=initial.memory x) ∧
 (∀ r,31200≤r → final.indices r=initial.indices r) ∧
 (∀ r,32≤r → final.registers r=initial.registers r) ∧
 ticks≤2*NLAToomRootExecution.rootClock radix (capacity NF NV)+100*capacity NF NV+156 := by
 have capPos : 0<capacity NF NV := by unfold capacity;omega
 have dfSupport:=NLAPolynomialDerivativeProgram.derivative_degree_lt (capacity NF NV) f hf
 have dvSupport:=NLAPolynomialDerivativeProgram.derivative_degree_lt (capacity NF NV) v hv
 have dvPadSupport:=support_mono (capacity NF NV-1) (capacity NF NV) v.derivative (Nat.sub_le _ _) dvSupport
 have mem0 : ∀ x,x<paddedDFBase NF NV B ∨ workspaceEnd radix NF NV B≤x → initial.memory x=initial.memory x := by intros;rfl
 have idx0 (r : ℕ) (hr : 31200≤r) : initial.indices r=initial.indices r:=rfl
 have reg0 (r : ℕ) (hr : 32≤r) : initial.registers r=initial.registers r:=rfl
 have trace0 : execute (criticalProgram radix) 0 initial=some initial:=by simp [execute]
 let a9:=prepared radix 8 9 padDFAssignments initial
 have ea9 : execute (criticalProgram radix) 7 initial=some a9 :=
   setup_execution radix 8 9 padDFAssignments (by decide) rfl initial hpc
 have ca9 : Cache radix NF NV fsrc vsrc B a9:=hCache.transfer radix NF NV fsrc vsrc B (fun r hr _=>prepared_index radix 8 9 r padDFAssignments initial (by simp [padDFAssignments,NLANaturalIndexCode.destination] <;> omega))
 obtain ⟨n9,m9,src9,dst9⟩:=padDFAssignments_values radix NF NV fsrc vsrc B initial hCache
 obtain ⟨t10,b10,e10,pc10,wPDF10,m10,i10,r10,cost10⟩ :=
   pad_trace radix 9 10 (capacity NF NV) (capacity NF NV-1) (dFBase NF NV B) (paddedDFBase NF NV B) (by decide) rfl f.derivative dfSupport (Nat.sub_le _ _)
     (Or.inr (Or.inr (by simp only [vBase,dFBase,dVBase,paddedDFBase,paddedDVBase,outputBase,workspaceEnd,Nat.mul_assoc] <;> omega))) a9 rfl n9 m9 src9 dst9
     (by simpa only [a9,prepared_memory] using hDF)
 have c10 : Cache radix NF NV fsrc vsrc B b10:=(ca9).transfer radix NF NV fsrc vsrc B (fun r hr _=>i10 r (by omega))
 have wF10 : ∀ i<capacity NF NV,readComplex b10.memory (B) i=(f).coeff i := by
   apply read_below_frame a9 b10 (B) (capacity NF NV) (paddedDFBase NF NV B) ((paddedDFBase NF NV B)+2*(capacity NF NV)) (f)
   · simpa only [a9,prepared_memory] using hF
   · exact m10
   · simp only [vBase,dFBase,dVBase,paddedDFBase,paddedDVBase,outputBase,workspaceEnd,Nat.mul_assoc] <;> omega
 have wV10 : ∀ i<capacity NF NV,readComplex b10.memory (vBase NF NV B) i=(v).coeff i := by
   apply read_below_frame a9 b10 (vBase NF NV B) (capacity NF NV) (paddedDFBase NF NV B) ((paddedDFBase NF NV B)+2*(capacity NF NV)) (v)
   · simpa only [a9,prepared_memory] using hV
   · exact m10
   · simp only [vBase,dFBase,dVBase,paddedDFBase,paddedDVBase,outputBase,workspaceEnd,Nat.mul_assoc] <;> omega
 have wDV10 : ∀ i<capacity NF NV-1,readComplex b10.memory (dVBase NF NV B) i=(v.derivative).coeff i := by
   apply read_below_frame a9 b10 (dVBase NF NV B) (capacity NF NV-1) (paddedDFBase NF NV B) ((paddedDFBase NF NV B)+2*(capacity NF NV)) (v.derivative)
   · simpa only [a9,prepared_memory] using hDV
   · exact m10
   · simp only [vBase,dFBase,dVBase,paddedDFBase,paddedDVBase,outputBase,workspaceEnd,Nat.mul_assoc] <;> omega
 have mem10:=memory_chain initial a9 b10 (paddedDFBase NF NV B) (workspaceEnd radix NF NV B) (paddedDFBase NF NV B) ((paddedDFBase NF NV B)+2*(capacity NF NV))
   (by intro x hx;exact congrFun (prepared_memory radix 8 9 padDFAssignments initial) x)
   m10 (by simp only [vBase,dFBase,dVBase,paddedDFBase,paddedDVBase,outputBase,workspaceEnd,Nat.mul_assoc] <;> omega) (by simp only [vBase,dFBase,dVBase,paddedDFBase,paddedDVBase,outputBase,workspaceEnd,Nat.mul_assoc] <;> omega)
 have idx10 (r : ℕ) (hr : 31200≤r) : b10.indices r=initial.indices r :=
   (i10 r (by omega)).trans ((prepared_index radix 8 9 r padDFAssignments initial (by simp [padDFAssignments,NLANaturalIndexCode.destination] <;> omega)).trans (idx0 r hr))
 have reg10 (r : ℕ) (hr : 32≤r) : b10.registers r=initial.registers r :=
   (r10 r (by omega)).trans ((congrFun (prepared_registers radix 8 9 padDFAssignments initial) r).trans (reg0 r hr))
 have trace10:=NLAScalarTrialSelector.execute_trans _ (0) (7+t10) initial initial b10 trace0
   (NLAScalarTrialSelector.execute_trans _ 7 t10 initial a9 b10 ea9 e10)
 let a11:=prepared radix 10 11 padDVAssignments b10
 have ea11 : execute (criticalProgram radix) 7 b10=some a11 :=
   setup_execution radix 10 11 padDVAssignments (by decide) rfl b10 pc10
 have ca11 : Cache radix NF NV fsrc vsrc B a11:=c10.transfer radix NF NV fsrc vsrc B (fun r hr _=>prepared_index radix 10 11 r padDVAssignments b10 (by simp [padDVAssignments,NLANaturalIndexCode.destination] <;> omega))
 obtain ⟨n11,m11,src11,dst11⟩:=padDVAssignments_values radix NF NV fsrc vsrc B b10 c10
 obtain ⟨t12,b12,e12,pc12,wPDV12,m12,i12,r12,cost12⟩ :=
   pad_trace radix 11 12 (capacity NF NV) (capacity NF NV-1) (dVBase NF NV B) (paddedDVBase NF NV B) (by decide) rfl v.derivative dvSupport (Nat.sub_le _ _)
     (Or.inr (Or.inr (by simp only [vBase,dFBase,dVBase,paddedDFBase,paddedDVBase,outputBase,workspaceEnd,Nat.mul_assoc] <;> omega))) a11 rfl n11 m11 src11 dst11
     (by simpa only [a11,prepared_memory] using wDV10)
 have c12 : Cache radix NF NV fsrc vsrc B b12:=(ca11).transfer radix NF NV fsrc vsrc B (fun r hr _=>i12 r (by omega))
 have wF12 : ∀ i<capacity NF NV,readComplex b12.memory (B) i=(f).coeff i := by
   apply read_below_frame a11 b12 (B) (capacity NF NV) (paddedDVBase NF NV B) ((paddedDVBase NF NV B)+2*(capacity NF NV)) (f)
   · simpa only [a11,prepared_memory] using wF10
   · exact m12
   · simp only [vBase,dFBase,dVBase,paddedDFBase,paddedDVBase,outputBase,workspaceEnd,Nat.mul_assoc] <;> omega
 have wV12 : ∀ i<capacity NF NV,readComplex b12.memory (vBase NF NV B) i=(v).coeff i := by
   apply read_below_frame a11 b12 (vBase NF NV B) (capacity NF NV) (paddedDVBase NF NV B) ((paddedDVBase NF NV B)+2*(capacity NF NV)) (v)
   · simpa only [a11,prepared_memory] using wV10
   · exact m12
   · simp only [vBase,dFBase,dVBase,paddedDFBase,paddedDVBase,outputBase,workspaceEnd,Nat.mul_assoc] <;> omega
 have wPDF12 : ∀ i<capacity NF NV,readComplex b12.memory (paddedDFBase NF NV B) i=(f.derivative).coeff i := by
   apply read_below_frame a11 b12 (paddedDFBase NF NV B) (capacity NF NV) (paddedDVBase NF NV B) ((paddedDVBase NF NV B)+2*(capacity NF NV)) (f.derivative)
   · simpa only [a11,prepared_memory] using wPDF10
   · exact m12
   · simp only [vBase,dFBase,dVBase,paddedDFBase,paddedDVBase,outputBase,workspaceEnd,Nat.mul_assoc] <;> omega
 have mem12:=memory_chain initial a11 b12 (paddedDFBase NF NV B) (workspaceEnd radix NF NV B) (paddedDVBase NF NV B) ((paddedDVBase NF NV B)+2*(capacity NF NV))
   (by intro x hx;rw [show a11.memory=b10.memory from prepared_memory radix 10 11 padDVAssignments b10];exact mem10 x hx)
   m12 (by simp only [vBase,dFBase,dVBase,paddedDFBase,paddedDVBase,outputBase,workspaceEnd,Nat.mul_assoc] <;> omega) (by simp only [vBase,dFBase,dVBase,paddedDFBase,paddedDVBase,outputBase,workspaceEnd,Nat.mul_assoc] <;> omega)
 have idx12 (r : ℕ) (hr : 31200≤r) : b12.indices r=initial.indices r :=
   (i12 r (by omega)).trans ((prepared_index radix 10 11 r padDVAssignments b10 (by simp [padDVAssignments,NLANaturalIndexCode.destination] <;> omega)).trans (idx10 r hr))
 have reg12 (r : ℕ) (hr : 32≤r) : b12.registers r=initial.registers r :=
   (r12 r (by omega)).trans ((congrFun (prepared_registers radix 10 11 padDVAssignments b10) r).trans (reg10 r hr))
 have trace12:=NLAScalarTrialSelector.execute_trans _ ((0)+(7+t10)) (7+t12) initial b10 b12 trace10
   (NLAScalarTrialSelector.execute_trans _ 7 t12 b10 a11 b12 ea11 e12)
 let a13:=prepared radix 12 13 scaleAssignments b12
 have ea13 : execute (criticalProgram radix) 4 b12=some a13:=
   setup_execution radix 12 13 scaleAssignments (by decide) rfl b12 pc12
 have ca13 : Cache radix NF NV fsrc vsrc B a13:=c12.transfer radix NF NV fsrc vsrc B
   (fun r hr _=>prepared_index radix 12 13 r scaleAssignments b12 (by simp [scaleAssignments,NLANaturalIndexCode.destination] <;> omega))
 obtain ⟨src13,n13⟩:=scaleAssignments_values radix NF NV fsrc vsrc B b12 c12
 let a14:=callResult radix 13 14 (scalarReady {a13 with pc:=0})
 have ea14 : execute (criticalProgram radix) 3 a13=some a14:=scale_literal_trace radix a13 rfl
 have ca14 : Cache radix NF NV fsrc vsrc B a14:=ca13.transfer radix NF NV fsrc vsrc B (by intros;rfl)
 have leading14 : leadingValue a14=(-1:ℂ) := scalarReady_value {a13 with pc:=0}
 have wPDV14 : ∀ i<capacity NF NV,readComplex a14.memory (paddedDVBase NF NV B) i=v.derivative.coeff i := by
   simpa only [a14,callResult,NLAToomDFSController.jumpState,relocateState,scalarReady,a13,prepared_memory] using wPDV12
 obtain ⟨b15,e15,pc15,wPDV15,m15,i15,r15⟩:=scale_minus_trace radix (capacity NF NV) (paddedDVBase NF NV B)
   v.derivative dvPadSupport a14 rfl src13 n13 leading14 wPDV14
 have c15 : Cache radix NF NV fsrc vsrc B b15:=ca14.transfer radix NF NV fsrc vsrc B (fun r hr _=>i15 r (by omega))
 have wF15 : ∀ i<capacity NF NV,readComplex b15.memory (B) i=(f).coeff i := by
   apply read_below_frame a14 b15 (B) (capacity NF NV) (paddedDVBase NF NV B) (paddedDVBase NF NV B+2*(capacity NF NV)) (f)
   · simpa only [a14,callResult,NLAToomDFSController.jumpState,relocateState,scalarReady,a13,prepared_memory] using wF12
   · exact m15
   · simp only [vBase,dFBase,dVBase,paddedDFBase,paddedDVBase,outputBase,workspaceEnd,Nat.mul_assoc] <;> omega
 have wV15 : ∀ i<capacity NF NV,readComplex b15.memory (vBase NF NV B) i=(v).coeff i := by
   apply read_below_frame a14 b15 (vBase NF NV B) (capacity NF NV) (paddedDVBase NF NV B) (paddedDVBase NF NV B+2*(capacity NF NV)) (v)
   · simpa only [a14,callResult,NLAToomDFSController.jumpState,relocateState,scalarReady,a13,prepared_memory] using wV12
   · exact m15
   · simp only [vBase,dFBase,dVBase,paddedDFBase,paddedDVBase,outputBase,workspaceEnd,Nat.mul_assoc] <;> omega
 have wPDF15 : ∀ i<capacity NF NV,readComplex b15.memory (paddedDFBase NF NV B) i=(f.derivative).coeff i := by
   apply read_below_frame a14 b15 (paddedDFBase NF NV B) (capacity NF NV) (paddedDVBase NF NV B) (paddedDVBase NF NV B+2*(capacity NF NV)) (f.derivative)
   · simpa only [a14,callResult,NLAToomDFSController.jumpState,relocateState,scalarReady,a13,prepared_memory] using wPDF12
   · exact m15
   · simp only [vBase,dFBase,dVBase,paddedDFBase,paddedDVBase,outputBase,workspaceEnd,Nat.mul_assoc] <;> omega
 have mem15:=memory_chain initial a14 b15 (paddedDFBase NF NV B) (workspaceEnd radix NF NV B) (paddedDVBase NF NV B) (paddedDVBase NF NV B+2*(capacity NF NV))
   (by intro x hx;change a13.memory x=initial.memory x;rw [show a13.memory=b12.memory from prepared_memory radix 12 13 scaleAssignments b12];exact mem12 x hx)
   m15 (by simp only [vBase,dFBase,dVBase,paddedDFBase,paddedDVBase,outputBase,workspaceEnd,Nat.mul_assoc] <;> omega) (by simp only [vBase,dFBase,dVBase,paddedDFBase,paddedDVBase,outputBase,workspaceEnd,Nat.mul_assoc] <;> omega)
 have idx15 (r : ℕ) (hr : 31200≤r) : b15.indices r=initial.indices r :=
   (i15 r (by omega)).trans ((prepared_index radix 12 13 r scaleAssignments b12 (by simp [scaleAssignments,NLANaturalIndexCode.destination] <;> omega)).trans (idx12 r hr))
 have reg15 (r : ℕ) (hr : 32≤r) : b15.registers r=initial.registers r :=
   (r15 r (by omega)).trans (((scalarReady_frames {a13 with pc:=0}).2.2 r (by omega)).trans
     ((congrFun (prepared_registers radix 12 13 scaleAssignments b12) r).trans (reg12 r hr)))
 have trace15:=NLAScalarTrialSelector.execute_trans _ (((0)+(7+t10))+(7+t12)) (4+(3+(18*(capacity NF NV)+8))) initial b12 b15 trace12
   (NLAScalarTrialSelector.execute_trans _ 4 (3+(18*(capacity NF NV)+8)) b12 a13 b15 ea13
     (NLAScalarTrialSelector.execute_trans _ 3 (18*(capacity NF NV)+8) a13 a14 b15 ea14 e15))
 let a16:=prepared radix 15 16 rowAssignments b15
 have ea16 : execute (criticalProgram radix) 8 b15=some a16:=
   setup_execution radix 15 16 rowAssignments (by decide) rfl b15 pc15
 have ca16 : Cache radix NF NV fsrc vsrc B a16:=c15.transfer radix NF NV fsrc vsrc B
   (fun r hr _=>prepared_index radix 15 16 r rowAssignments b15 (by simp [rowAssignments,NLANaturalIndexCode.destination] <;> omega))
 obtain ⟨n16,df16,f16,v16,dv16,out16⟩:=rowAssignments_values radix NF NV fsrc vsrc B b15 c15
 obtain ⟨t17,b17,e17,pc17,w17,m17,i17,r17,cost17⟩:=row_critical_trace radix (capacity NF NV) B (vBase NF NV B)
   (paddedDFBase NF NV B) (paddedDVBase NF NV B) (outputBase NF NV B) hk capPos
   (by simp only [vBase,dFBase,dVBase,paddedDFBase,paddedDVBase,outputBase,workspaceEnd,Nat.mul_assoc] <;> omega) (by simp only [vBase,dFBase,dVBase,paddedDFBase,paddedDVBase,outputBase,workspaceEnd,Nat.mul_assoc] <;> omega) (by simp only [vBase,dFBase,dVBase,paddedDFBase,paddedDVBase,outputBase,workspaceEnd,Nat.mul_assoc] <;> omega) (by simp only [vBase,dFBase,dVBase,paddedDFBase,paddedDVBase,outputBase,workspaceEnd,Nat.mul_assoc] <;> omega) f v hf hv
   a16 rfl n16 df16 f16 v16 dv16 out16
   (by simpa only [a16,prepared_memory] using wF15)
   (by simpa only [a16,prepared_memory] using wV15)
   (by simpa only [a16,prepared_memory] using wPDF15)
   (by simpa only [a16,prepared_memory] using wPDV15)
 have c17 : Cache radix NF NV fsrc vsrc B b17:=ca16.transfer radix NF NV fsrc vsrc B (fun r hr _=>i17 r hr)
 have mem17:=memory_chain initial a16 b17 (paddedDFBase NF NV B) (workspaceEnd radix NF NV B) (outputBase NF NV B) (outputBase NF NV B+2*((4+67*radix)*(capacity NF NV)))
   (by intro x hx;rw [show a16.memory=b15.memory from prepared_memory radix 15 16 rowAssignments b15];exact mem15 x hx)
   m17 (by simp only [vBase,dFBase,dVBase,paddedDFBase,paddedDVBase,outputBase,workspaceEnd,Nat.mul_assoc] <;> omega) (by simp only [vBase,dFBase,dVBase,paddedDFBase,paddedDVBase,outputBase,workspaceEnd,Nat.mul_assoc] <;> omega)
 have idx17 (r : ℕ) (hr : 31200≤r) : b17.indices r=initial.indices r :=
   (i17 r (by omega)).trans ((prepared_index radix 15 16 r rowAssignments b15 (by simp [rowAssignments,NLANaturalIndexCode.destination] <;> omega)).trans (idx15 r hr))
 have reg17 (r : ℕ) (hr : 32≤r) : b17.registers r=initial.registers r :=
   (r17 r hr).trans ((congrFun (prepared_registers radix 15 16 rowAssignments b15) r).trans (reg15 r hr))
 have trace17:=NLAScalarTrialSelector.execute_trans _ ((((0)+(7+t10))+(7+t12))+(4+(3+(18*(capacity NF NV)+8)))) (8+t17) initial b15 b17 trace15
   (NLAScalarTrialSelector.execute_trans _ 8 t17 b15 a16 b17 ea16 e17)
 let final:=prepared radix 17 18 returnAssignments b17
 have e18 : execute (criticalProgram radix) 8 b17=some final:=
   setup_execution radix 17 18 returnAssignments (by decide) rfl b17 pc17
 obtain ⟨count18,out18,end18⟩:=returnAssignments_values radix NF NV fsrc vsrc B b17 c17
 have hWords : ∀ i<2*(capacity NF NV)-1,readComplex final.memory (outputBase NF NV B) i=(f.derivative*v-f*v.derivative).coeff i := by
   simpa only [final,prepared_memory] using w17
 have hMem : ∀ x,x<(paddedDFBase NF NV B) ∨ (workspaceEnd radix NF NV B)≤x → final.memory x=initial.memory x := by
   intro x hx;rw [show final.memory=b17.memory from prepared_memory radix 17 18 returnAssignments b17];exact mem17 x hx
 have hIdx (r : ℕ) (hr : 31200≤r) : final.indices r=initial.indices r :=
   (prepared_index radix 17 18 r returnAssignments b17 (by simp [returnAssignments,NLANaturalIndexCode.destination] <;> omega)).trans (idx17 r hr)
 have hReg (r : ℕ) (hr : 32≤r) : final.registers r=initial.registers r :=
   (congrFun (prepared_registers radix 17 18 returnAssignments b17) r).trans (reg17 r hr)
 have hPc : final.pc=address radix 18:=rfl
 refine ⟨(((((0)+(7+t10))+(7+t12))+(4+(3+(18*(capacity NF NV)+8))))+(8+t17))+8,final,
   NLAScalarTrialSelector.execute_trans _ _ 8 initial b17 final trace17 e18,
   root_halted radix final hPc,hPc,count18,out18,end18,hWords,hMem,hIdx,hReg,?_⟩
 omega

end NLABrentKungCriticalSuffix
