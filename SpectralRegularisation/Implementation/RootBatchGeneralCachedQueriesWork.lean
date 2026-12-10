module

public import SpectralRegularisation.Implementation.RootBatchGeneralSignBankWork
public import SpectralRegularisation.Implementation.RootBatchPenaltyCachedComplexWork

@[expose] public section

/-! The two-component execution and its frame use the observed sign banks
directly. Reuses the charged caller proofs and pointer assignments of
component_exec and cached_complex, independently of cofactor rank. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 11000
namespace NLARootBatch.Proxy
open DeterministicSpectralRegularisation NLARootBatch.Packed NLARootBatch.Gather NLAResolventTrueVectors
  NLARootLocalStagePotential NLABalancedRecoveryStageSequence NLANaturalIndexCode

theorem bank_component_exec {n : ℕ} (signs : MachineState) (rawPtr nomPtr : Bool→ℕ) (sg : SignBank n signs rawPtr nomPtr)
    (a : MachineState) (pc : a.pc=0) (imag : Bool) (bits : ℕ) (H : ℤ) (M : ℕ→ℕ→ℤ)
    (H1 : 1≤H) (radixSize : (4*n:ℤ)*H^2<(2^bits:ℕ)) (bounds : ∀ i<n,∀ j<n,-H≤M i j ∧ M i j≤H)
    (dim : a.indices 130800=n) (kb : a.indices 131161=bits) (bias : a.registers 131160=(H:ℝ))
    (radix : a.registers 131161=((2^bits:ℕ):ℝ)) (width : a.registers 131162=((2^bits:ℕ):ℝ)^n)
    (res : Resident bits n n H M (a.indices (colSlot imag)) (a.indices (biasSlot imag)) a.memory)
    (colsOut : a.indices (colSlot imag)+n≤outputPtr imag a) (biasOut : a.indices (biasSlot imag)+n≤outputPtr imag a)
    (raw : ∀ j<n,a.memory (a.indices 131166+j)=signs.memory (rawPtr true+j))
    (nom : a.memory (a.indices 131167)=signs.memory (nomPtr true)) :
    ∃ t f,execute (componentQuery imag) t a=some f ∧ Halted (componentQuery imag) f ∧
      t≤11*n+n*(7*bits+27)+29 ∧
      (∀ i<n,f.memory (outputPtr imag a+i)=∑ j∈Finset.range n,(a.registers 131163*(M i j:ℝ))*
        signs.memory (nomPtr true+j)) ∧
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
  obtain ⟨t,g,ex,h,c,val,_,frame⟩:=bank_query_resident signs rawPtr nomPtr sg s rfl true bits n H M H1 radixSize bounds
    dn dh db zero (by simpa [s,bankState,rr] using bias) (by simpa [s,bankState,rr] using radix)
    (by simpa [s,bankState,rr] using width) (by rwa [cols,bi,orig]) (by rwa [cols,out]) (by rwa [bi,out])
    (by rwa [si,orig]) (by rwa [ns,orig])
  have sub:=execute_sequence bankReals signedQuery b (bankState b) g 4 t em hm ex
  have all:=execute_sequence (program (queryArgs imag)) (sequenceProgram bankReals signedQuery) a m _ 10 _ idx.1 idx.2.1 sub
  have stop:=halted_sequence (program (queryArgs imag)) (sequenceProgram bankReals signedQuery) _ (halted_sequence bankReals signedQuery g h)
  rw [mesh,out] at val
  rw [out,orig] at frame
  exact ⟨_,_,all,stop,by omega,val,frame,fun i hi=>⟨((signed_high ex i hi).1).trans (keep i hi),((signed_high ex i hi).2).trans (regs i hi)⟩⟩


theorem bank_cached_complex {n : ℕ} (signs : MachineState) (rawPtr nomPtr : Bool→ℕ) (sg : SignBank n signs rawPtr nomPtr)
    (a : MachineState) (pc : a.pc=0) (bits : ℕ) (H : ℤ) (M : Bool→ℕ→ℕ→ℤ)
    (H1 : 1≤H) (radixSize : (4*n:ℤ)*H^2<(2^bits:ℕ))
    (bounds : ∀ side,∀ i<n,∀ j<n,-H≤M side i j ∧ M side i j≤H) (c : PairCache n bits H M a)
    (raw : ∀ j<n,a.memory (a.indices 131166+j)=signs.memory (rawPtr true+j))
    (nom : a.memory (a.indices 131167)=signs.memory (nomPtr true)) :
    ∃ t f,execute twoComponents t a=some f ∧ Halted twoComponents f ∧ t≤2*(11*n+n*(7*bits+27)+29)+1 ∧
      (∀ side,∀ i<n,f.memory (outputPtr side a+i)=∑ j∈Finset.range n,(a.registers 131163*(M side i j:ℝ))*
        signs.memory (nomPtr true+j)) ∧ PairCache n bits H M f ∧
      (∀ x,(x<a.indices 131150 ∨ a.indices 131150+2*n≤x) → f.memory x=a.memory x) ∧
      (∀ i,clean i → f.indices i=a.indices i ∧ f.registers i=a.registers i) := by
  have r : outputPtr false a=a.indices 131150:=by simp [outputPtr]
  obtain ⟨t,g,ex,h,ct,row,frame,ix⟩:=bank_component_exec signs rawPtr nomPtr sg a pc false bits H (M false)
    H1 radixSize (bounds _) c.dim c.kb c.bias c.radix c.width (c.tables _) (by rw [r];exact c.cols _)
      (by rw [r];exact c.biases _) raw nom
  let s:={g with pc:=0}
  have jx (i : ℕ) (cl : clean i) : s.indices i=a.indices i ∧ s.registers i=a.registers i:=ix i cl
  have lowWords (x : ℕ) (hb : x<a.indices 131150) : s.memory x=a.memory x:=frame x (Or.inl (by rw [r];exact hb))
  have k:=c.frame jx lowWords
  have si : outputPtr true s=a.indices 131150+n:=by simp [outputPtr,(jx 131150 (by decide)).1,k.dim]
  have qr : s.indices 131150=a.indices 131150:=(jx _ (by decide)).1
  have post : s.indices 131150≤outputPtr true s:=by rw [si,qr];omega
  obtain ⟨v,last,ey,hy,cv,im,fr,keep⟩:=bank_component_exec signs rawPtr nomPtr sg s rfl true bits H (M true)
    H1 radixSize (bounds _) k.dim k.kb k.bias k.radix k.width (k.tables _) ((k.cols _).trans post)
    ((k.biases _).trans post) (fun j hj=>by rw [(jx 131166 (by decide)).1];exact (lowWords _ (by have:=c.rawLive;omega)).trans (raw j hj))
    (by rw [(jx 131167 (by decide)).1];exact (lowWords _ c.nomLive).trans nom)
  have joined (i : ℕ) (cl : clean i) : last.indices i=a.indices i ∧ last.registers i=a.registers i:=
    ⟨((keep i cl).1).trans (jx i cl).1,((keep i cl).2).trans (jx i cl).2⟩
  have before (x : ℕ) (hx : x<a.indices 131150) : last.memory x=a.memory x:=
    (fr x (Or.inl (by rw [si];omega))).trans (lowWords x hx)
  let f:=relocateState (componentQuery false).length last
  have cache : PairCache n bits H M f:=c.frame (fun i hi=>joined i hi) before
  have all:=execute_sequence (componentQuery false) (componentQuery true) a g last t v ex h ey
  refine ⟨_,f,all,halted_sequence _ _ _ hy,by omega,?_,cache,?_,joined⟩
  · intro side i hi
    cases side
    · exact (fr _ (Or.inl (by rw [r,si];omega))).trans (row i hi)
    · have eq : outputPtr true a=outputPtr true s:=by simp [outputPtr,c.dim,k.dim,qr]
      rw [eq];exact (im i hi).trans (by rw [(jx 131163 (by decide)).2])
  · intro x hx
    rcases hx with low|high
    · exact before x low
    · exact (fr x (Or.inr (by rw [si];omega))).trans (frame x (Or.inr (by rw [r];omega)))


end NLARootBatch.Proxy
end
