module

public import SpectralRegularisation.Implementation.QuotientProductDFSKernelCallsWork
public import SpectralRegularisation.Implementation.QuotientProductDFSSpectrumGeometryWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductDFSDecoder
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAQuotientProductDFSProgram NLAQuotientProductDFSCalls
open NLAQuotientProductDFSCached NLAQuotientProductBFSShape
open NLAQuotientProductDFSSpectrumGeometry

theorem decoder_execution (hRoot arenaRoot aRoot bRoot h arena S : ℕ)
    (fftInput fft : MachineState) (hp : fft.pc=address 23)
    (hg : Globals hRoot arenaRoot aRoot bRoot fft) (hn : NodeData h arena S fft)
    (hFFT : NLAQuotientFFTRoot.Result (h/2+1) (coefficientDim h) (runtimeStep h)
      (arena+20*2^h) (arena+28*2^h) fftInput fft) :
    ∃ticks final decoderInput,execute dfsProgram ticks fft=some final ∧
      final.pc=address 25 ∧ NodeData h arena S final ∧
      NLARootFFTOverlapDecoder.Result (transformLength h) (blockWidth h)
        (fft.indices 15) arena decoderInput final ∧
      decoderInput.memory=fft.memory ∧
      (∀i,73000 ≤ i → final.indices i=fft.indices i) ∧
      (∀i,10 ≤ i → final.registers i=fft.registers i) ∧ ticks ≤ 500*2^h := by
 let a:=prepared 23 24 decoderAssignments fft
 have hea:=setup_execution 23 24 decoderAssignments (by decide) rfl fft hp
 have hd : a.indices 65000=transformLength h ∧ a.indices 65001=blockWidth h ∧
     a.indices 65002=fft.indices 15 ∧ a.indices 65003=arena := by
  simpa only [a,prepared_indices] using decoder_ready hRoot arenaRoot aRoot bRoot
   h arena S (fft.indices 15) fft hg hn rfl
 have hcap : transformLength h*blockWidth h=2*2^h := by
  unfold transformLength
  rw [Nat.mul_assoc,capacity_factorization]
 have hN : 0<2^h := pow_pos (by decide) h
 have hL : 0<transformLength h := by unfold transformLength blockCount;positivity
 have hb : 1 ≤ blockWidth h := by
  have hp : 0<blockWidth h:=by unfold blockWidth;positivity
  omega
 have hpointer : arena+4*2^h ≤ fft.indices 15 := by
  rcases hFFT.outputPlace with heq|heq|heq
  · rw [heq]
    omega
  · rw [heq]
    omega
  · rw [heq]
    omega
 have hsep : arena+2*(transformLength h)*(blockWidth h) ≤ fft.indices 15 := by
  have heq : 2*(transformLength h)*(blockWidth h)=2*(transformLength h*blockWidth h) := by ring
  rw [heq,hcap]
  omega
 have hInputs : NLARootFFTOverlapDecoder.InputData (transformLength h) (blockWidth h)
      (fft.indices 15) arena {a with pc:=0} :=
  ⟨hd.1,hd.2.1,hd.2.2.1,hd.2.2.2,hL,Or.inr hsep⟩
 obtain ⟨td,z,hez,hhz,hzpc,ht,hr⟩:=
  NLARootFFTOverlapDecoder.decoderProgram_correct (transformLength h) (blockWidth h)
    (fft.indices 15) arena {a with pc:=0} rfl hInputs
 let final:=callResult 24 25 z
 have heFinal:=execute_call 24 25 NLARootFFTOverlapDecoder.decoderProgram
  (by decide) rfl a z rfl td hez hhz
 have ham : a.memory=fft.memory:=prepared_memory 23 24 decoderAssignments fft
 have har : a.registers=fft.registers:=prepared_reals 23 24 decoderAssignments fft
 have hai : ∀i,73000 ≤ i → a.indices i=fft.indices i := by
  intro i hi
  rw [show a.indices=(run decoderAssignments fft).indices
    from prepared_indices 23 24 _ fft]
  exact low_assignments _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) fft i hi
 have hfi : ∀i,73000 ≤ i → final.indices i=fft.indices i :=
  fun i hi=>(hr.indexFrame i (by omega)).trans (hai i hi)
 refine ⟨decoderAssignments.length+1+(td+1),final,a,?_,rfl,?_,?_,ham,hfi,?_,?_⟩
 · rw [execute_add,hea,Option.bind_some]
   exact heFinal
 · exact node_transfer h arena S fft final hn
    (fun i hi=>hfi i (by have :=nodeKey_high i hi;omega))
 · constructor
   · simpa only [final,callResult_memory] using hr.values
   · simpa only [final,callResult_memory] using hr.memoryFrame
   · simpa only [final,callResult_indices] using hr.indexFrame
   · simpa only [final,callResult_reals] using hr.realFrame
 · intro i hi
   exact (hr.realFrame i hi).trans (congrFun har i)
 · have hLb : transformLength h ≤ transformLength h*blockWidth h := by
    simpa using Nat.mul_le_mul_left (transformLength h) hb
   have ht2 : td ≤ 400*2^h := by
    have hmul : 100*(transformLength h)*(blockWidth h+1)=
        100*(transformLength h*blockWidth h)+100*transformLength h := by ring
    rw [hmul,hcap] at ht
    rw [hcap] at hLb
    omega
   simp only [decoderAssignments,List.length_cons,List.length_nil]
   omega

end NLAQuotientProductDFSDecoder
