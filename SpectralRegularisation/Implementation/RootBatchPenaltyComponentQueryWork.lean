module

public import SpectralRegularisation.Implementation.RootBatchResidentSignedTablesWork
public import SpectralRegularisation.Implementation.RootBatchPenaltyPaperPrecisionWork
public import SpectralRegularisation.Implementation.RootBatchRoutePhaseCoefficientsWork

@[expose] public section

/-! Local caller for one of the two cached real components of the
explicit proxy matrix. The two outputs occupy successive n-word buffers
and the table bank is preserved by each query. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 11000
namespace NLARootBatch.Proxy
open DeterministicSpectralRegularisation NLARootBatch.Packed NLARootBatch.Gather NLAResolventTrueVectors
  NLARootLocalStagePotential NLABalancedRecoveryStageSequence NLANaturalIndexCode

def colSlot (imag : Bool) : ℕ := if imag then 131164 else 131162
def biasSlot (imag : Bool) : ℕ := if imag then 131165 else 131163
def outputPtr (imag : Bool) (a : MachineState) := a.indices 131150+(if imag then a.indices 130800 else 0)
def queryArgs (imag : Bool) : List Assignment := [
  .literal 131039 0,.add 131000 130800 131039,.add 131011 130800 131039,.add 131012 131161 131039,
  .add 131022 131039 131039,.add 131001 (colSlot imag) 131039,.add 131013 (biasSlot imag) 131039,
  .add 131002 131166 131039,.add 131023 131167 131039,.add 131014 131150 (if imag then 130800 else 131039)]
def bankReals : Program := [.copy 131010 131160 1,.copy 131015 131161 2,.copy 131016 131162 3,.copy 131024 131163 4,.halt]
def bankState (s : MachineState) : MachineState :=
  {s with pc:=4,registers:=Function.update (Function.update (Function.update (Function.update s.registers
    131010 (s.registers 131160)) 131015 (s.registers 131161)) 131016 (s.registers 131162)) 131024 (s.registers 131163)}
def componentQuery (imag : Bool) := sequenceProgram (program (queryArgs imag)) (sequenceProgram bankReals signedQuery)

def lowDestination (i : Option ℕ) : Bool := match i with
  | none => true
  | some k => decide (k<64 ∨ (131000 ≤ k ∧ k<131040))
theorem signed_low_indices : signedQuery.all (fun I=>lowDestination I.indexDestination)=true:=by decide
theorem signed_low_registers : signedQuery.all (fun I=>lowDestination (NLARealRegisterFrames.registerDestination I))=true:=by decide

theorem signed_high {s f : MachineState} {t : ℕ} (ex : execute signedQuery t s=some f) (i : ℕ) (hi : (64 ≤ i ∧ i<131000) ∨ 131040 ≤ i) :
    f.indices i=s.indices i ∧ f.registers i=s.registers i := by
  constructor
  · apply execute_keeps_index signedQuery i t s f _ ex
    apply List.all_eq_true.mpr;intro I hm
    have ip:=(List.all_eq_true.mp signed_low_indices) I hm
    apply decide_eq_true
    cases e : I.indexDestination with
    | none => simp [e]
    | some k =>
      have lb : k<64 ∨ (131000 ≤ k ∧ k<131040):=by simpa only [e,lowDestination,decide_eq_true_eq] using ip
      simp only [e,ne_eq,Option.some.injEq];omega
  · apply NLARealRegisterFrames.execute_keeps_real signedQuery i t s f _ ex
    apply List.all_eq_true.mpr;intro I hm
    have ip:=(List.all_eq_true.mp signed_low_registers) I hm
    apply decide_eq_true
    cases e : NLARealRegisterFrames.registerDestination I with
    | none => simp [e]
    | some k =>
      have lb : k<64 ∨ (131000 ≤ k ∧ k<131040):=by simpa only [e,lowDestination,decide_eq_true_eq] using ip
      simp only [e,ne_eq,Option.some.injEq];omega

theorem component_exec {n : ℕ} (p : Parameters) (D : SourceData n 1 1) (z : Fin n→ℂ)
    (start signs : MachineState) (ticks : ℕ) (sg : Signed p D z start signs ticks)
    (a : MachineState) (pc : a.pc=0) (imag : Bool) (bits : ℕ) (H : ℤ) (M : ℕ→ℕ→ℤ)
    (H1 : 1≤H) (radixSize : (4*n:ℤ)*H^2<(2^bits:ℕ)) (bounds : ∀ i<n,∀ j<n,-H≤M i j ∧ M i j≤H)
    (dim : a.indices 130800=n) (kb : a.indices 131161=bits) (bias : a.registers 131160=(H:ℝ))
    (radix : a.registers 131161=((2^bits:ℕ):ℝ)) (width : a.registers 131162=((2^bits:ℕ):ℝ)^n)
    (res : Resident bits n n H M (a.indices (colSlot imag)) (a.indices (biasSlot imag)) a.memory)
    (colsOut : a.indices (colSlot imag)+n≤outputPtr imag a) (biasOut : a.indices (biasSlot imag)+n≤outputPtr imag a)
    (raw : ∀ j<n,a.memory (a.indices 131166+j)=signs.memory (rawSignBase true n start+j))
    (nom : a.memory (a.indices 131167)=signs.memory (nominalSignBase true n start)) :
    ∃ t f,execute (componentQuery imag) t a=some f ∧ Halted (componentQuery imag) f ∧
      t≤11*n+n*(7*bits+27)+29 ∧
      (∀ i<n,f.memory (outputPtr imag a+i)=∑ j∈Finset.range n,(a.registers 131163*(M i j:ℝ))*
        signs.memory (nominalSignBase true n start+j)) ∧
      (∀ x,(x<outputPtr imag a ∨ outputPtr imag a+n≤x) → f.memory x=a.memory x) ∧
      (∀ i,((64 ≤ i ∧ i<131000) ∨ 131040 ≤ i) → f.indices i=a.indices i ∧ f.registers i=a.registers i) := by
  let m:=run (queryArgs imag) a
  let b:={m with pc:=0}
  let s:={bankState b with pc:=0}
  have idx:=program_correct (queryArgs imag) a pc
  have em : execute bankReals 4 b=some (bankState b):=by simp [execute,step,bankReals,bankState,b]
  have hm : Halted bankReals (bankState b):=rfl
  have orig : s.memory=a.memory:=run_memory (queryArgs imag) a
  have rr : b.registers=a.registers:=run_reals (queryArgs imag) a
  have keys : s.indices 131000=n ∧ s.indices 131011=n ∧ s.indices 131012=bits ∧ s.indices 131022=0 ∧
      s.indices 131001=a.indices (colSlot imag) ∧ s.indices 131013=a.indices (biasSlot imag) ∧
      s.indices 131014=outputPtr imag a ∧ s.indices 131002=a.indices 131166 ∧ s.indices 131023=a.indices 131167:=by
    cases imag <;> simp [s,bankState,b,m,queryArgs,run,applyAssignment,destination,value,Function.update,
      colSlot,biasSlot,outputPtr,dim,kb]
  obtain ⟨dn,dh,db,zero,cols,bi,out,si,ns⟩:=keys
  have keep (i : ℕ) (hi : (64 ≤ i ∧ i<131000) ∨ 131040 ≤ i) : s.indices i=a.indices i:=by
    change (run (queryArgs imag) a).indices i=a.indices i
    apply run_index_outside;intro w hw
    have ne : i∉(queryArgs imag).map destination:=by simp [queryArgs,destination];omega
    exact fun eq=>ne (List.mem_map.mpr ⟨w,hw,eq.symm⟩)
  have regs (i : ℕ) (hi : (64 ≤ i ∧ i<131000) ∨ 131040 ≤ i) : s.registers i=a.registers i:=by
    simp [s,bankState,rr,show i≠131010 by omega,show i≠131015 by omega,show i≠131016 by omega,show i≠131024 by omega]
  have mesh : s.registers 131024=a.registers 131163:=by simp [s,bankState,rr]
  obtain ⟨t,g,ex,h,c,val,_,frame⟩:=query_resident p D z start signs ticks sg s rfl true bits n H M H1 radixSize bounds
    dn dh db zero (by simpa [s,bankState,rr] using bias) (by simpa [s,bankState,rr] using radix)
    (by simpa [s,bankState,rr] using width) (by rwa [cols,bi,orig]) (by rwa [cols,out]) (by rwa [bi,out])
    (by rwa [si,orig]) (by rwa [ns,orig])
  have sub:=execute_sequence bankReals signedQuery b (bankState b) g 4 t em hm ex
  have all:=execute_sequence (program (queryArgs imag)) (sequenceProgram bankReals signedQuery) a m _ 10 _ idx.1 idx.2.1 sub
  have stop:=halted_sequence (program (queryArgs imag)) (sequenceProgram bankReals signedQuery) _ (halted_sequence bankReals signedQuery g h)
  rw [mesh,out] at val
  rw [out,orig] at frame
  exact ⟨_,_,all,stop,by omega,val,frame,fun i hi=>⟨((signed_high ex i hi).1).trans (keep i hi),((signed_high ex i hi).2).trans (regs i hi)⟩⟩

end NLARootBatch.Proxy
end
