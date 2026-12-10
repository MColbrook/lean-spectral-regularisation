module

public import SpectralRegularisation.Implementation.QuotientProductDFSSpectrumGeometryWork
public import SpectralRegularisation.Implementation.QuotientProductDFSKernelCallsWork
public import SpectralRegularisation.Implementation.QuotientProductDFSEffectsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductDFSSpectrum
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree
open NLAQuotientProductDFSProgram NLAQuotientProductDFSCalls NLAQuotientProductDFSCached
open NLAQuotientProductDFSKernelCalls NLAQuotientProductDFSEffects NLAQuotientProductBFSShape
open NLAQuotientProductDFSSpectrumGeometry

theorem spectrum_execution (hRoot arenaRoot aRoot bRoot h arena S source : ℕ) (left : Bool)
    (s : MachineState) (hp : s.pc=address (startBlock left))
    (hg : Globals hRoot arenaRoot aRoot bRoot s) (hn : NodeData h arena S s)
    (hsource : s.indices (inputRegister left)=source) (hSource : source+2*2^h ≤ arena) :
    ∃ticks final packInput packed fftInput fft,
      execute dfsProgram ticks s=some final ∧ final.pc=address (startBlock left+6) ∧
      NLAQuotientPolynomialPackingRoot.Result (blockCount h) (blockWidth h) source
        (target h arena left) packInput packed ∧ packInput.memory=s.memory ∧
      NLAQuotientFFTRoot.Result (h/2+1) (coefficientDim h) (runtimeStep h)
        (target h arena left) (arena+28*2^h) fftInput fft ∧ fftInput.memory=packed.memory ∧
      (∀i,i<transformLength h*coefficientDim h →
        readComplex final.memory (target h arena left) i=
        readComplex fft.memory (fft.indices 15) i) ∧
      (∀x,(x<target h arena left ∨ target h arena left+8*2^h ≤ x) ∧
        (x<arena+28*2^h ∨ arena+44*2^h ≤ x) → final.memory x=s.memory x) ∧
      (∀i,73000 ≤ i → final.indices i=s.indices i) ∧
      (∀i,10 ≤ i → final.registers i=s.registers i) ∧
      ticks ≤ 3000*2^h*(h+1) := by
 let B:=startBlock left
 let a:=prepared B (B+1) (packAssignments (inputRegister left) (outputRegister left)) s
 have hea:=setup_execution B (B+1) (packAssignments (inputRegister left) (outputRegister left))
  (by cases left <;> decide) (by cases left <;> rfl) s hp
 have hda : a.indices 66000=blockCount h ∧ a.indices 66001=blockWidth h ∧
     a.indices 66002=source ∧ a.indices 66003=target h arena left := by
  simpa only [a,prepared_indices] using pack_ready hRoot arenaRoot aRoot bRoot h arena S
   (inputRegister left) (outputRegister left) source (target h arena left) s hg hn
    (by cases left <;> simp [inputRegister]) (by cases left <;> simp [outputRegister])
    hsource (target_eq h arena S left s hn)
 obtain ⟨tp,p,hep,hpp,hPack,hpTime⟩:=packing_call (B+1) (B+2) (blockCount h) (blockWidth h)
  source (target h arena left) (by cases left <;> decide) (by cases left <;> rfl)
  a rfl hda.1 hda.2.1 hda.2.2.1 hda.2.2.2 (packing_separate h arena source left hSource)
 have ham : a.memory=s.memory:=prepared_memory B (B+1) _ s
 have har : a.registers=s.registers:=prepared_reals B (B+1) _ s
 have hai : ∀i,73000 ≤ i → a.indices i=s.indices i := by
  intro i hi
  rw [show a.indices=(run (packAssignments (inputRegister left) (outputRegister left)) s).indices
    from prepared_indices B (B+1) _ s]
  exact low_assignments _ (Or.inr (Or.inl ⟨_,_,rfl⟩)) s i hi
 have hpi : ∀i,73000 ≤ i → p.indices i=s.indices i :=
  fun i hi=>(hPack.indexFrame i (by omega)).trans (hai i hi)
 have hgp:=globals_transfer hRoot arenaRoot aRoot bRoot s p hg (fun i hi _=>hpi i hi)
 have hnp:=node_transfer h arena S s p hn (fun i hi=>hpi i (by have :=nodeKey_high i hi;omega))
 let fstart:=prepared (B+2) (B+3) (fftAssignments (outputRegister left)) p
 have heFstart:=setup_execution (B+2) (B+3) (fftAssignments (outputRegister left))
  (by cases left <;> decide) (by cases left <;> rfl) p hpp
 have hdF : fstart.indices 63000=h/2+1 ∧ fstart.indices 63001=coefficientDim h ∧
      fstart.indices 63002=runtimeStep h ∧ fstart.indices 63003=target h arena left ∧
      fstart.indices 63004=arena+28*2^h := by
  simpa only [fstart,prepared_indices] using fft_ready hRoot arenaRoot aRoot bRoot h arena S
   (outputRegister left) (target h arena left) p hgp hnp
    (by cases left <;> simp [outputRegister]) (target_eq h arena S left p hnp)
 have hDpos : 0<coefficientDim h := by
  rw [coefficientDim_eq]
  exact pow_pos (by decide) _
 have hFSource : target h arena left+
     NLAQuotientFFTInvariant.bufferSpan (h/2+1) (coefficientDim h) ≤ arena+28*2^h := by
  rw [span]
  exact target_before h arena left
 obtain ⟨tf,f,hef,hfp,hFFT,hfTime⟩:=fft_call (B+3) (B+4) (h/2+1) (coefficientDim h)
  (runtimeStep h) (target h arena left) (arena+28*2^h)
  (by cases left <;> decide) (by cases left <;> rfl) fstart rfl
  hdF.1 hdF.2.1 hdF.2.2.1 hdF.2.2.2.1 hdF.2.2.2.2
  hDpos (fun _=>root_capacity h) hFSource
 have hfm : fstart.memory=p.memory:=prepared_memory (B+2) (B+3) _ p
 have hfr : fstart.registers=p.registers:=prepared_reals (B+2) (B+3) _ p
 have hfi0 : ∀i,73000 ≤ i → fstart.indices i=p.indices i := by
  intro i hi
  rw [show fstart.indices=(run (fftAssignments (outputRegister left)) p).indices
    from prepared_indices (B+2) (B+3) _ p]
  exact low_assignments _ (Or.inr (Or.inr (Or.inl ⟨_,rfl⟩))) p i hi
 have hfi : ∀i,73000 ≤ i → f.indices i=s.indices i :=
  fun i hi=>(hFFT.indexFrame i (by omega)).trans ((hfi0 i hi).trans (hpi i hi))
 have hgf:=globals_transfer hRoot arenaRoot aRoot bRoot s f hg (fun i hi _=>hfi i hi)
 have hnf:=node_transfer h arena S s f hn (fun i hi=>hfi i (by have :=nodeKey_high i hi;omega))
 let c:=prepared (B+4) (B+5) (copyAssignments (outputRegister left)) f
 have hec:=setup_execution (B+4) (B+5) (copyAssignments (outputRegister left))
  (by cases left <;> decide) (by cases left <;> rfl) f hfp
 have hdc : c.indices 0=transformLength h*coefficientDim h ∧
      c.indices 16=f.indices 15 ∧ c.indices 17=target h arena left ∧ c.indices 20=1 := by
  simpa only [c,prepared_indices] using copy_ready hRoot arenaRoot aRoot bRoot h arena S
   (outputRegister left) (target h arena left) (f.indices 15) f hgf hnf
    (by cases left <;> simp [outputRegister]) rfl (target_eq h arena S left f hnf)
 obtain ⟨tc,final,heFinal,hFinalPc,hCopy,hCopyFrame,hCopyIndex,hCopyReal,hcTime⟩:=
  copy_call (B+5) (B+6) (transformLength h*coefficientDim h) (f.indices 15) (target h arena left)
   (by cases left <;> decide) (by cases left <;> rfl) c rfl
    hdc.1 hdc.2.1 hdc.2.2.1 hdc.2.2.2 (copy_separate h arena (f.indices 15) left hFFT.outputPlace)
 have hcm : c.memory=f.memory:=prepared_memory (B+4) (B+5) _ f
 have hcr : c.registers=f.registers:=prepared_reals (B+4) (B+5) _ f
 have hci : ∀i,73000 ≤ i → c.indices i=f.indices i := by
  intro i hi
  rw [show c.indices=(run (copyAssignments (outputRegister left)) f).indices
    from prepared_indices (B+4) (B+5) _ f]
  exact low_assignments _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨_,rfl⟩)))) f i hi
 have compose : ∀(x y z : MachineState)(u v : ℕ),
     execute dfsProgram u x=some y → execute dfsProgram v y=some z →
     execute dfsProgram (u+v) x=some z := by
  intro x y z u v hu hv
  rw [execute_add,hu,Option.bind_some,hv]
 have h01:=compose s a p _ _ hea hep
 have h02:=compose s p fstart _ _ h01 heFstart
 have h03:=compose s fstart f _ _ h02 hef
 have h04:=compose s f c _ _ h03 hec
 have h05:=compose s c final _ _ h04 heFinal
 refine ⟨(packAssignments (inputRegister left) (outputRegister left)).length+1+tp+
   ((fftAssignments (outputRegister left)).length+1)+tf+
   ((copyAssignments (outputRegister left)).length+1)+tc,
   final,a,p,fstart,f,h05,hFinalPc,hPack,ham,hFFT,hfm,?_,?_,?_,?_,?_⟩
 · intro i hi
   simpa only [hcm] using hCopy i hi
 · intro x hx
   have hcOutside : x<target h arena left ∨
       target h arena left+2*(transformLength h*coefficientDim h) ≤ x := by
    rw [transform_volume]
    omega
   have hfOutside : x<arena+28*2^h ∨
       NLAQuotientFFTInvariant.arenaEnd (h/2+1) (coefficientDim h) (arena+28*2^h) ≤ x := by
    rw [arena_end]
    exact hx.2
   have hpOutside : x<target h arena left ∨
       target h arena left+8*blockCount h*blockWidth h ≤ x := by
    have heq : 8*blockCount h*blockWidth h=8*(blockCount h*blockWidth h):=by ring
    rw [heq,capacity_factorization]
    exact hx.1
   exact (hCopyFrame x hcOutside).trans ((congrFun hcm x).trans
    ((hFFT.memoryFrame x hfOutside).trans ((congrFun hfm x).trans
      ((hPack.memoryFrame x hpOutside).trans (congrFun ham x)))))
 · intro i hi
   exact (hCopyIndex i (by omega)).trans ((hci i hi).trans (hfi i hi))
 · intro i hi
   exact (hCopyReal i (by omega)).trans ((congrFun hcr i).trans
    ((hFFT.realFrame i hi).trans ((congrFun hfr i).trans
      ((hPack.realFrame i hi).trans (congrFun har i)))))
 · have hmpos : 0<blockCount h := by unfold blockCount;exact pow_pos (by decide) _
   have hbpos : 0<blockWidth h := by unfold blockWidth;exact pow_pos (by decide) _
   have hpBound:=hpTime.trans (Nat.add_le_add_right
    (NLAQuotientPolynomialPackingLoop.packingClock_le_volume (blockCount h) (blockWidth h) hmpos hbpos) 1)
   have hpBound2 : tp ≤ 100*2^h+1 := by
    simpa only [Nat.mul_assoc,capacity_factorization h] using hpBound
   rw [volume h] at hfTime
   rw [transform_volume h] at hcTime
   have hN : 1 ≤ 2^h := Nat.succ_le_of_lt (pow_pos (by decide) h)
   have hq : h/2+1+1 ≤ 2*(h+1) := by omega
   have hqClock:=Nat.mul_le_mul_left (1200*2^h) hq
   simp only [packAssignments,fftAssignments,copyAssignments,List.length_cons,List.length_nil]
   nlinarith only [hpBound2,hfTime,hcTime,hqClock,hN]

end NLAQuotientProductDFSSpectrum
