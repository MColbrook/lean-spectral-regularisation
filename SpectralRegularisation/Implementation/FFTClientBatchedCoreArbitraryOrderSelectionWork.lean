module

/- Attributed source port of BatchedCoreArbitraryOrderSelectionWork; original pinned source SHA256 5227861249cc349f86306c5a4d1d974f61c0751f3e3e13015aa799843015eab0. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreArbitraryOrderSetupWork
public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreArbitraryOrderSelection
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreArbitraryOrderSetup
open NLABatchedCoreDyadicOrder

def depth (L : Layout) : ℕ := Nat.clog 2 (max L.halfPrecision L.alpha)
def precision (L : Layout) : ℕ := 2^depth L

def selectionProgram : Program := sequenceProgram (program rawAssignments) orderProgram
def preparationProgram : Program := sequenceProgram selectionProgram (program addressAssignments)

theorem selectionProgram_correct (L : Layout) (s : MachineState)
    (hp : s.pc=0) (hi : Inputs L s) :
    ∃ t,execute selectionProgram (3*depth L+25) s=some t ∧ Halted selectionProgram t ∧
      RawCached L t ∧ t.indices 100=depth L ∧ t.indices 103=precision L ∧
      L.halfPrecision ≤ precision L ∧ L.alpha ≤ precision L ∧ 0<precision L ∧
      precision L<2*max 1 (max L.halfPrecision L.alpha) ∧
      t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i,28000 ≤ i → t.indices i=s.indices i) := by
  let a:=run rawAssignments s
  obtain ⟨ea,ha,_pa⟩:=program_correct rawAssignments s hp
  have hLen : rawAssignments.length=16 := by decide
  have hn : a.indices 4=L.halfPrecision := by
    simp [a,rawAssignments,run,applyAssignment,destination,value,hi.precision_eq]
  have hw : a.indices 1=L.alpha := by
    simp [a,rawAssignments,run,applyAssignment,destination,value,hi.alpha_eq]
  obtain ⟨b,eb,hb,_pb,db,nb,hnB,hwB,hpos,hupper,_least,mb,rb,ib⟩:=
    orderProgram_correct L.halfPrecision L.alpha {a with pc:=0} rfl hn hw
  have hN : b.indices 103=precision L := by rw [nb,db];rfl
  let t:=relocateState (program rawAssignments).length b
  have he:=execute_sequence (program rawAssignments) orderProgram s a b 16
    (3*depth L+8) (by simpa only [hLen] using ea) ha eb
  have ht : Halted selectionProgram t := halted_sequence _ _ b hb
  have hc : RawCached L {a with pc:=0} := raw_transfer L a {a with pc:=0} (raw_values L s hi) (fun _ _=>rfl)
  have hcB : RawCached L b := raw_transfer L {a with pc:=0} b hc (fun i his => ib i (by omega))
  have hn' : L.halfPrecision ≤ precision L := by simpa only [hN] using hnB
  have hw' : L.alpha ≤ precision L := by simpa only [hN] using hwB
  have hpos' : 0<precision L := by simpa only [hN] using hpos
  have hu' : precision L<2*max 1 (max L.halfPrecision L.alpha) := by simpa only [hN] using hupper
  have hcT : RawCached L t := raw_transfer L b t hcB (fun _ _=>rfl)
  refine ⟨t,?_,ht,hcT,db,hN,hn',hw',hpos',hu',?_,?_,?_⟩
  · rw [show 3*depth L+25=16+1+(3*depth L+8) by omega]
    exact he
  · exact mb.trans (run_memory rawAssignments s)
  · exact rb.trans (run_reals rawAssignments s)
  · intro i his
    exact (ib i (by omega)).trans (by
      change (run rawAssignments s).indices i=s.indices i
      apply run_index_outside
      intro a ha
      have h : ∀ a∈rawAssignments,destination a<28000 := by simp [rawAssignments,destination]
      have hd:=h a ha
      omega)

theorem preparationProgram_correct (L : Layout) (s : MachineState)
    (hp : s.pc=0) (hi : Inputs L s) :
    ∃ t,execute preparationProgram (3*depth L+39) s=some t ∧ Halted preparationProgram t ∧
      PaddedCached L (precision L) (depth L) t ∧
      L.halfPrecision ≤ precision L ∧ L.alpha ≤ precision L ∧ 0<precision L ∧
      precision L<2*max 1 (max L.halfPrecision L.alpha) ∧
      t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i,28000 ≤ i → t.indices i=s.indices i) := by
  obtain ⟨a,ea,ha,ca,da,na,hn,hw,hpos,hup,ma,ra,ia⟩:=selectionProgram_correct L s hp hi
  let b:=run addressAssignments {a with pc:=0}
  obtain ⟨eb,hb,_pb⟩:=program_correct addressAssignments {a with pc:=0} rfl
  have hLen : addressAssignments.length=13 := by decide
  have he:=execute_sequence selectionProgram (program addressAssignments) s a b (3*depth L+25) 13
    ea ha (by simpa only [hLen] using eb)
  let t:=relocateState selectionProgram.length b
  have ht : Halted preparationProgram t := halted_sequence _ _ b hb
  have ca0 : RawCached L {a with pc:=0} := raw_transfer L a {a with pc:=0} ca (fun _ _=>rfl)
  have cb : PaddedCached L (precision L) (depth L) b :=
    address_values L (precision L) (depth L) {a with pc:=0} ca0 na da
  have cbT : PaddedCached L (precision L) (depth L) t :=
    padded_transfer L (precision L) (depth L) b t cb (fun _ _=>rfl)
  refine ⟨t,?_,ht,cbT,
    hn,hw,hpos,hup,?_,?_,?_⟩
  · rw [show 3*depth L+39=(3*depth L+25)+1+13 by omega]
    exact he
  · exact (run_memory addressAssignments {a with pc:=0}).trans ma
  · exact (run_reals addressAssignments {a with pc:=0}).trans ra
  · intro i his
    apply Eq.trans _ (ia i his)
    change (run addressAssignments {a with pc:=0}).indices i=a.indices i
    apply run_index_outside
    intro a ha
    have h : ∀ a∈addressAssignments,destination a<28000 := by simp [addressAssignments,destination]
    have hd:=h a ha
    omega

end NLAFFTClientBatchedCoreArbitraryOrderSelection
