module

/- Attributed source port of BatchedCoreStoppedZeroExecutionWork; original pinned source SHA256 a96c5b1fb186ddc9abc472dc5f00db99833c6f04673cf6640f01b58891af2f6c. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedZeroSetupWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreStoppedZeroExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedCoreStoppedCache NLAFFTClientBatchedCoreStoppedZeroSetup

def zeroProgram : Program := embedProgram (code zeroAssignments 0)
  NLABatchedPolynomialWindowProgram.panelProgram [] .halt

theorem zeroProgram_correct (L : NLAFFTClientBatchedCoreTwoProductData.Layout) (s : MachineState)
    (hp : s.pc=0) (hc : RootCached L s) :
    ∃ ticks t,execute zeroProgram ticks s=some t ∧ Halted zeroProgram t ∧
      ticks ≤ L.beta*(8*L.outputCount+41)+56 ∧ RootCached L t ∧
      (∀ row<L.beta,∀ k<L.outputCount,
        NLAPolynomialDegree.readComplex t.memory L.output (row*L.outputCount+k)=0) ∧
      (∀ z,z<L.output ∨ L.output+2*L.outputCount*L.beta ≤ z → t.memory z=s.memory z) ∧
      (∀ i,27000 ≤ i → t.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let before:=code zeroAssignments 0
  let a:=run zeroAssignments s
  let P:=NLAFFTClientBatchedCoreRowPadding.panel L.beta 0 L.outputCount 0 0 L.output
  have hl : before.length=14 := by simp only [before,code_length,assignment_lengths.1]
  have ea : execute zeroProgram 14 s=some a := by
    have he:=code_execute zeroAssignments []
      (NLABatchedPolynomialWindowProgram.panelProgram.map (relocateInstruction before.length .halt)) s hp
    simpa only [zeroProgram,embedProgram,List.nil_append,List.append_nil,List.length_nil,
      code_length,assignment_lengths.1,hl,a] using he
  have pa : a.pc=before.length := by
    rw [hl]
    simpa only [a,assignment_lengths.1] using (program_correct zeroAssignments s hp).2.2
  obtain ⟨tt,t,et,halt,_pt,ct,completed,_h0,_h1,_h2,_h15,_h16,mt,it,rt⟩:=
    NLABatchedPolynomialWindowExecution.panelProgram_in_caller before [] .halt P a pa
      (zero_inputs L s hc) (by simp [P,NLAFFTClientBatchedCoreRowPadding.panel])
        (by simp [P,NLAFFTClientBatchedCoreRowPadding.panel])
  have ha : RootCached L a := cache_transfer L s a hc (fun i hi => (setup_high s i hi).1)
  have ht : RootCached L t := cache_transfer L a t ha (fun i hi => it i (by omega))
  refine ⟨14+tt,t,?_,halt,?_,ht,?_,?_,?_,?_⟩
  · rw [execute_add,ea,Option.bind_some]
    exact et
  · have hct : tt ≤ L.beta*(8*L.outputCount+41)+42 := by
      simpa only [P,NLAFFTClientBatchedCoreRowPadding.panel,Nat.mul_one,Nat.mul_zero,Nat.add_zero] using ct
    omega
  · intro row hr k hk
    have hRows:=NLAFFTClientBatchedCoreRowPadding.completed_rows L.beta 0 L.outputCount 0 0 L.output
      a.memory t.memory (by simpa only [P,NLAFFTClientBatchedCoreRowPadding.panel,Nat.mul_one] using completed)
    have h:=hRows row hr k hk
    simpa [NLAFFTClientPolynomialCoefficientArrayView.rowPolynomial] using h
  · intro z hz
    exact (mt z (by simpa only [P,NLAFFTClientBatchedCoreRowPadding.panel,Nat.mul_one] using hz)).trans
      (congrFun (run_memory zeroAssignments s) z)
  · intro i hi
    exact (it i (by omega)).trans (setup_high s i (by omega)).1
  · intro i hi
    exact (rt i hi).trans (congrFun (run_reals zeroAssignments s) i)

end NLAFFTClientBatchedCoreStoppedZeroExecution
