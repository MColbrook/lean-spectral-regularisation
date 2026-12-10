module

public import SpectralRegularisation.Implementation.QuotientProductDFSKernelCallsWork
public import SpectralRegularisation.Implementation.QuotientProductDFSSpectrumGeometryWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductDFSThirdFFT
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAQuotientProductDFSProgram NLAQuotientProductDFSCalls
open NLAQuotientProductDFSCached NLAQuotientProductBFSShape
open NLAQuotientProductDFSKernelCalls NLAQuotientProductDFSSpectrumGeometry

theorem third_fft (hRoot arenaRoot aRoot bRoot h arena S : ℕ) (s : MachineState)
    (hp : s.pc=address 21) (hg : Globals hRoot arenaRoot aRoot bRoot s)
    (hn : NodeData h arena S s) :
    ∃ticks fftInput fft,execute dfsProgram ticks s=some fft ∧ fft.pc=address 23 ∧
      NodeData h arena S fft ∧
      NLAQuotientFFTRoot.Result (h/2+1) (coefficientDim h) (runtimeStep h)
        (arena+20*2^h) (arena+28*2^h) fftInput fft ∧
      fftInput.memory=s.memory ∧
      (∀i,73000 ≤ i → fft.indices i=s.indices i) ∧
      (∀i,10 ≤ i → fft.registers i=s.registers i) ∧
      ticks ≤ 2500*2^h*(h+1) := by
 let a:=prepared 21 22 (fftAssignments 73118) s
 have hea:=setup_execution 21 22 (fftAssignments 73118) (by decide) rfl s hp
 have hdata : a.indices 63000=h/2+1 ∧ a.indices 63001=coefficientDim h ∧
     a.indices 63002=runtimeStep h ∧ a.indices 63003=arena+20*2^h ∧
     a.indices 63004=arena+28*2^h := by
  simpa only [a,prepared_indices] using fft_ready hRoot arenaRoot aRoot bRoot
   h arena S 73118 (arena+20*2^h) s hg hn (by decide) hn.shape.products_eq
 have hD : 0<coefficientDim h := by
  rw [coefficientDim_eq]
  exact pow_pos (by decide) _
 have hsep : arena+20*2^h+
     NLAQuotientFFTInvariant.bufferSpan (h/2+1) (coefficientDim h) ≤ arena+28*2^h := by
  rw [span]
  omega
 obtain ⟨tf,f,hef,hfp,hFFT,ht⟩:=fft_call 22 23 (h/2+1) (coefficientDim h)
  (runtimeStep h) (arena+20*2^h) (arena+28*2^h) (by decide) rfl
  a rfl hdata.1 hdata.2.1 hdata.2.2.1 hdata.2.2.2.1 hdata.2.2.2.2
  hD (fun _=>root_capacity h) hsep
 have ham : a.memory=s.memory:=prepared_memory 21 22 _ s
 have har : a.registers=s.registers:=prepared_reals 21 22 _ s
 have hai : ∀i,73000 ≤ i → a.indices i=s.indices i := by
  intro i hi
  rw [show a.indices=(run (fftAssignments 73118) s).indices
    from prepared_indices 21 22 _ s]
  exact low_assignments _ (Or.inr (Or.inr (Or.inl ⟨_,rfl⟩))) s i hi
 have hfi : ∀i,73000 ≤ i → f.indices i=s.indices i :=
  fun i hi=>(hFFT.indexFrame i (by omega)).trans (hai i hi)
 refine ⟨(fftAssignments 73118).length+1+tf,a,f,?_,hfp,?_,hFFT,ham,hfi,?_,?_⟩
 · rw [execute_add,hea,Option.bind_some]
   exact hef
 · exact node_transfer h arena S s f hn
    (fun i hi=>hfi i (by have :=nodeKey_high i hi;omega))
 · intro i hi
   exact (hFFT.realFrame i hi).trans (congrFun har i)
 · rw [volume h] at ht
   have hN : 1 ≤ 2^h:=Nat.succ_le_of_lt (pow_pos (by decide) h)
   have hq : h/2+1+1 ≤ 2*(h+1):=by omega
   have hqClock:=Nat.mul_le_mul_left (1200*2^h) hq
   simp only [fftAssignments,List.length_cons,List.length_nil]
   nlinarith only [ht,hqClock,hN]

end NLAQuotientProductDFSThirdFFT
