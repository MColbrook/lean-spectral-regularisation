module

/- Attributed source port of BatchedGeneralQRemainderInitialWork; original pinned source SHA256 82fd0b8ed70342f76931289184f23bfd068c33fb79b0ed332883483d43205f13. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQRemainderDataWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedGeneralQRemainderInitial
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedGeneralQQuotientData NLAFFTClientBatchedGeneralQRemainderData

def initialAssignments : List Assignment := [
  .literal 30099 0,.add 30000 0 30099,.add 30001 1 30099,.add 30002 2 30099,
  .add 30003 15 30099,.add 30004 16 30099,.add 30005 17 30099,
  .add 30006 18 30099,.add 30007 19 30099,
  .literal 30098 1,.literal 30097 2,
  .mul 30010 30000 30097,.sub 30010 30010 30098,.sub 30011 30010 30098,
  .add 30012 30000 30098,.sub 30013 30012 30010,.sub 30013 30012 30013]

structure CachedDims (L : Layout) (s : MachineState) : Prop where
  n_eq : s.indices 30000=L.n
  width_eq : s.indices 30001=L.width
  rhs_eq : s.indices 30002=L.rhs
  q_eq : s.indices 30003=L.qsource
  u_eq : s.indices 30004=L.usource
  v_eq : s.indices 30005=L.vsource
  w_eq : s.indices 30006=L.wsource
  base_eq : s.indices 30007=L.base
  count_eq : s.indices 30010=count L
  quotient_eq : s.indices 30011=quotientCount L
  plus_eq : s.indices 30012=L.n+1
  modulus_eq : s.indices 30013=modulusCount L
  zero_eq : s.indices 30099=0
  one_eq : s.indices 30098=1
  two_eq : s.indices 30097=2

theorem initial_length : initialAssignments.length=17 := by decide

theorem dims_transfer (L : Layout) (s t : MachineState) (h : CachedDims L s)
    (hi : ∀ i,30000 ≤ i → t.indices i=s.indices i) : CachedDims L t := by
  constructor
  · exact (hi _ (by decide)).trans h.n_eq
  · exact (hi _ (by decide)).trans h.width_eq
  · exact (hi _ (by decide)).trans h.rhs_eq
  · exact (hi _ (by decide)).trans h.q_eq
  · exact (hi _ (by decide)).trans h.u_eq
  · exact (hi _ (by decide)).trans h.v_eq
  · exact (hi _ (by decide)).trans h.w_eq
  · exact (hi _ (by decide)).trans h.base_eq
  · exact (hi _ (by decide)).trans h.count_eq
  · exact (hi _ (by decide)).trans h.quotient_eq
  · exact (hi _ (by decide)).trans h.plus_eq
  · exact (hi _ (by decide)).trans h.modulus_eq
  · exact (hi _ (by decide)).trans h.zero_eq
  · exact (hi _ (by decide)).trans h.one_eq
  · exact (hi _ (by decide)).trans h.two_eq

theorem initial_values (L : Layout) (s : MachineState) (hi : NLAFFTClientBatchedGeneralQQuotientSetup.Inputs L s) :
    CachedDims L (run initialAssignments s) := by
  constructor <;> simp [initialAssignments,run,applyAssignment,destination,value,
    hi.n_eq,hi.width_eq,hi.rhs_eq,hi.q_eq,hi.u_eq,hi.v_eq,hi.w_eq,hi.base_eq,
    count,quotientCount,NLABatchedGeneralQOrderLift.quotientCount,modulusCount,Nat.mul_comm,Nat.sub_sub] <;> omega

theorem initial_low (s : MachineState) (i : ℕ) (hi : i<30000) :
    (run initialAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have h : ∀ a∈initialAssignments,30000 ≤ destination a := by simp [initialAssignments,destination]
  have hd:=h a ha
  omega

theorem initial_high (s : MachineState) (i : ℕ) (hi : 30200 ≤ i) :
    (run initialAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have h : ∀ a∈initialAssignments,destination a<30200 := by simp [initialAssignments,destination]
  have hd:=h a ha
  omega

theorem initial_inputs (L : Layout) (s : MachineState) (hi : NLAFFTClientBatchedGeneralQQuotientSetup.Inputs L s) :
    NLAFFTClientBatchedGeneralQQuotientSetup.Inputs L (run initialAssignments s) := by
  constructor
  · exact (initial_low s 0 (by decide)).trans hi.n_eq
  · exact (initial_low s 1 (by decide)).trans hi.width_eq
  · exact (initial_low s 2 (by decide)).trans hi.rhs_eq
  · exact (initial_low s 15 (by decide)).trans hi.q_eq
  · exact (initial_low s 16 (by decide)).trans hi.u_eq
  · exact (initial_low s 17 (by decide)).trans hi.v_eq
  · exact (initial_low s 18 (by decide)).trans hi.w_eq
  · exact (initial_low s 19 (by decide)).trans hi.base_eq

end NLAFFTClientBatchedGeneralQRemainderInitial
