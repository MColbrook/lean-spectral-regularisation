module

/- Attributed source port of BatchedGeneralQLiftCropEntriesWork; original pinned source SHA256 b93dc00d360d1ffa98100f647cae30d9aee22144d564a81e1a81f61f4eab71e5. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQLiftSetupWork
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQLiftAlgebraWork
public import SpectralRegularisation.Implementation.FFTClientBatchedOrdinaryRowCropWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedGeneralQLiftCropEntries
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
open NLAFFTClientBatchedGeneralQLiftData NLAFFTClientBatchedGeneralQLiftSetup NLAFFTClientBatchedGeneralQLiftAlgebra NLABatchedGeneralQOrderLift
open NLAFFTClientBatchedCoreHalfSwapCoefficient NLAPolynomialDegree

def cropEntry : Program:=sequenceProgram (program cropAssignments) NLAFFTClientBatchedOrdinaryRowCrop.rowCropProgram
def reverseEntry : Program:=sequenceProgram (program reverseAssignments) NLABatchedRowReverseProgram.rowReverseProgram

def cropBase (L : Layout) (source : ℕ) : ℕ:=source+2*coreCount L.n*L.rhs+2*coreCount L.n
def reverseBase (L : Layout) (source : ℕ) : ℕ:=source+2*quotientCount L.n*L.rhs

theorem cropEntry_correct (L : Layout) (initial : ℕ → ℝ) (source : ℕ) (s : MachineState)
    (hpc : s.pc=0) (hc : Cached L s) (h15 : s.indices 15=source)
    (h16 : s.indices 16=source+2*coreCount L.n*L.rhs)
    (hSource : ∀ col : Fin L.rhs,∀ k<coreCount L.n,
      readComplex s.memory source (col.val*coreCount L.n+k)=
        (Polynomial.X^(gap L.n)*lowSum L initial col).coeff k) :
    ∃ ticks t,execute cropEntry ticks s=some t ∧ Halted cropEntry t ∧
      ticks ≤ L.rhs*(20*quotientCount L.n+41)+73 ∧ Cached L t ∧
      t.indices 15=cropBase L source ∧ t.indices 16=reverseBase L (cropBase L source) ∧
      Rows t.memory (cropBase L source) L.rhs (quotientCount L.n)
        (fun row=>if h : row<L.rhs then lowSum L initial ⟨row,h⟩ else 0) ∧
      (∀ z,z<cropBase L source ∨ reverseBase L (cropBase L source) ≤ z → t.memory z=s.memory z) ∧
      (∀ i,28700 ≤ i → t.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let a:=run cropAssignments s
  obtain ⟨ea,ha,_pa⟩:=program_correct cropAssignments s hpc
  obtain ⟨a0,a1,a2,a3,a15,a16⟩:=crop_values L s hc source h15 h16
  have hCount : quotientCount L.n ≤ coreCount L.n:=by dsimp only [coreCount];omega
  have hBefore : source+2*gap L.n+2*(L.rhs*coreCount L.n+quotientCount L.n) ≤ cropBase L source := by
    apply le_of_eq
    dsimp only [cropBase,coreCount]
    ring
  obtain ⟨tt,b,eb,hb,ct,_b0,_b2,b15,b16,values,mb,ib,rb⟩:=
    NLAFFTClientBatchedOrdinaryRowCrop.rowCropProgram_correct L.rhs (coreCount L.n) (quotientCount L.n)
      (gap L.n) source (cropBase L source) {a with pc:=0} rfl a0 a1 a2 a3 a15 a16 hCount hBefore
  have ca : Cached L a:=cached_transfer L s a hc
    (setting_high cropAssignments (Or.inr (Or.inr (Or.inl rfl))) s)
  have cb : Cached L b:=cached_transfer L a b ca (fun i hi=>ib i (by omega))
  have rows:=cropped_rows L initial s.memory b.memory source (cropBase L source) hSource
    (by simpa only [a,run_memory] using values)
  let t:=relocateState (program cropAssignments).length b
  have he:=execute_sequence (program cropAssignments) NLAFFTClientBatchedOrdinaryRowCrop.rowCropProgram
    s a b 9 tt (by simpa only [crop_length] using ea) ha eb
  have ht : Halted cropEntry t:=halted_sequence _ _ b hb
  have cbt : Cached L t:=cached_transfer L b t cb (fun _ _=>rfl)
  refine ⟨9+1+tt,t,he,ht,by omega,cbt,b15,b16,?_,?_,?_,?_⟩
  · simpa only [t,relocateState] using rows
  · intro z hz
    exact (mb z hz).trans (congrFun (run_memory cropAssignments s) z)
  · intro i hi
    exact (ib i (by omega)).trans
      (setting_high cropAssignments (Or.inr (Or.inr (Or.inl rfl))) s i (by omega))
  · intro i hi
    exact (rb i hi).trans (congrFun (run_reals cropAssignments s) i)

theorem reverseEntry_correct (L : Layout) (initial : ℕ → ℝ) (source : ℕ) (s : MachineState)
    (hpc : s.pc=0) (hc : Cached L s) (h15 : s.indices 15=source)
    (h16 : s.indices 16=reverseBase L source)
    (hRows : Rows s.memory source L.rhs (quotientCount L.n)
      (fun row=>if h : row<L.rhs then lowSum L initial ⟨row,h⟩ else 0)) :
    ∃ ticks t,execute reverseEntry ticks s=some t ∧ Halted reverseEntry t ∧
      ticks ≤ L.rhs*(11*quotientCount L.n+17)+23 ∧ Cached L t ∧
      t.indices 15=reverseBase L source ∧ t.indices 16=reverseBase L source+2*quotientCount L.n*L.rhs ∧
      (∀ col : Fin L.rhs,∀ k<quotientCount L.n,
        readComplex t.memory (reverseBase L source) (col.val*quotientCount L.n+k)=
          (quotientModel L initial col).coeff k) ∧
      (∀ z,z<reverseBase L source ∨ reverseBase L source+2*quotientCount L.n*L.rhs ≤ z → t.memory z=s.memory z) ∧
      (∀ i,28700 ≤ i → t.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let a:=run reverseAssignments s
  obtain ⟨ea,ha,_pa⟩:=program_correct reverseAssignments s hpc
  obtain ⟨a0,a1,a15,a16⟩:=reverse_values L s hc
  obtain ⟨tt,b,eb,hb,_pb,ct,values,_b0,_b1,b15,b16,mb,ib,rb⟩:=
    NLAFFTClientBatchedRowReverseExecution.rowReverseProgram_correct L.rhs (quotientCount L.n) source (reverseBase L source)
      {a with pc:=0} rfl a0 a1 (a15.trans h15) (a16.trans h16)
        (Or.inl (by dsimp only [reverseBase];nlinarith))
  have ca : Cached L a:=cached_transfer L s a hc
    (setting_high reverseAssignments (Or.inr (Or.inr (Or.inr rfl))) s)
  have cb : Cached L b:=cached_transfer L a b ca (fun i hi=>ib i (by omega))
  have output:=reversed_quotient_rows L initial s.memory b.memory source (reverseBase L source) hRows
    (by simpa only [a,run_memory] using values)
  let t:=relocateState (program reverseAssignments).length b
  have he:=execute_sequence (program reverseAssignments) NLABatchedRowReverseProgram.rowReverseProgram
    s a b 2 tt (by simpa only [reverse_length] using ea) ha eb
  have ht : Halted reverseEntry t:=halted_sequence _ _ b hb
  have cbt : Cached L t:=cached_transfer L b t cb (fun _ _=>rfl)
  refine ⟨2+1+tt,t,he,ht,by omega,cbt,b15,?_,?_,?_,?_,?_⟩
  · simpa only [t,relocateState,Nat.mul_comm L.rhs (2*quotientCount L.n)] using b16
  · simpa only [t,relocateState] using output
  · intro z hz
    exact (mb z (by simpa only [Nat.mul_comm L.rhs (2*quotientCount L.n)] using hz)).trans
      (congrFun (run_memory reverseAssignments s) z)
  · intro i hi
    exact (ib i (by omega)).trans
      (setting_high reverseAssignments (Or.inr (Or.inr (Or.inr rfl))) s i (by omega))
  · intro i hi
    exact (rb i hi).trans (congrFun (run_reals reverseAssignments s) i)

end NLAFFTClientBatchedGeneralQLiftCropEntries
