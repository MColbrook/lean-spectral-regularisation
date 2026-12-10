module

/- Attributed source port of BatchedGeneralQQuotientSetupWork; original pinned source SHA256 64e14f4f247f3a2f147239067e86e195ed9b212d5b0e769c94e9e719304915ee. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQQuotientDataWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedGeneralQQuotientSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFFTClientBatchedGeneralQQuotientData

structure Inputs (L : Layout) (s : MachineState) : Prop where
  n_eq : s.indices 0=L.n
  width_eq : s.indices 1=L.width
  rhs_eq : s.indices 2=L.rhs
  q_eq : s.indices 15=L.qsource
  u_eq : s.indices 16=L.usource
  v_eq : s.indices 17=L.vsource
  w_eq : s.indices 18=L.wsource
  base_eq : s.indices 19=L.base

def setupAssignments : List Assignment := [
  .literal 28899 0,.add 28800 0 28899,.add 28801 1 28899,.add 28802 2 28899,
  .add 28803 15 28899,.add 28804 16 28899,.add 28805 17 28899,
  .add 28806 18 28899,.add 28807 19 28899,
  .literal 28898 1,.literal 28897 2,.literal 28896 4,.add 28812 28800 28898,
  .mul 28820 28801 28800,.mul 28820 28820 28897,.add 28810 28807 28820,
  .mul 28820 28802 28800,.mul 28820 28820 28897,.add 28811 28810 28820,
  .add 0 28801 28899,.add 1 28800 28899,.add 15 28804 28899,.add 16 28807 28899]

def rightAssignments : List Assignment := [
  .add 0 28802 28899,.add 1 28800 28899,.add 15 28806 28899,.add 16 28810 28899]

def preparationAssignments : List Assignment := [
  .add 0 28800 28899,.add 1 28801 28899,.add 15 28803 28899,
  .add 16 28805 28899,.add 17 28811 28899]

def liftAssignments : List Assignment := [
  .add 28720 15 28899,.mul 28721 28812 28896,.add 19 16 28721,
  .add 0 28800 28899,.add 1 28801 28899,.add 2 28802 28899,
  .add 15 28807 28899,.add 16 28720 28899,.add 17 28810 28899]

structure Cached (L : Layout) (s : MachineState) : Prop where
  n_eq : s.indices 28800=L.n
  width_eq : s.indices 28801=L.width
  rhs_eq : s.indices 28802=L.rhs
  q_eq : s.indices 28803=L.qsource
  u_eq : s.indices 28804=L.usource
  v_eq : s.indices 28805=L.vsource
  w_eq : s.indices 28806=L.wsource
  base_eq : s.indices 28807=L.base
  right_eq : s.indices 28810=reversedRight L
  prep_eq : s.indices 28811=preparationBase L
  plus_eq : s.indices 28812=L.n+1
  zero_eq : s.indices 28899=0
  one_eq : s.indices 28898=1
  two_eq : s.indices 28897=2
  four_eq : s.indices 28896=4

theorem setup_length : setupAssignments.length=23 := by decide
theorem right_length : rightAssignments.length=4 := by decide
theorem preparation_length : preparationAssignments.length=5 := by decide
theorem lift_length : liftAssignments.length=9 := by decide

theorem cached_transfer (L : Layout) (s t : MachineState) (hc : Cached L s)
    (h : ∀ i,28800 ≤ i → t.indices i=s.indices i) : Cached L t := by
  constructor
  · exact (h _ (by decide)).trans hc.n_eq
  · exact (h _ (by decide)).trans hc.width_eq
  · exact (h _ (by decide)).trans hc.rhs_eq
  · exact (h _ (by decide)).trans hc.q_eq
  · exact (h _ (by decide)).trans hc.u_eq
  · exact (h _ (by decide)).trans hc.v_eq
  · exact (h _ (by decide)).trans hc.w_eq
  · exact (h _ (by decide)).trans hc.base_eq
  · exact (h _ (by decide)).trans hc.right_eq
  · exact (h _ (by decide)).trans hc.prep_eq
  · exact (h _ (by decide)).trans hc.plus_eq
  · exact (h _ (by decide)).trans hc.zero_eq
  · exact (h _ (by decide)).trans hc.one_eq
  · exact (h _ (by decide)).trans hc.two_eq
  · exact (h _ (by decide)).trans hc.four_eq

theorem setup_values (L : Layout) (s : MachineState) (hi : Inputs L s) :
    Cached L (run setupAssignments s) ∧
      (run setupAssignments s).indices 0=L.width ∧ (run setupAssignments s).indices 1=L.n ∧
      (run setupAssignments s).indices 15=L.usource ∧ (run setupAssignments s).indices 16=L.base := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · constructor <;> simp [setupAssignments,run,applyAssignment,destination,value,
      hi.n_eq,hi.width_eq,hi.rhs_eq,hi.q_eq,hi.u_eq,hi.v_eq,hi.w_eq,hi.base_eq,
      reversedRight,preparationBase,Nat.mul_comm,Nat.add_assoc]
  all_goals simp [setupAssignments,run,applyAssignment,destination,value,
    hi.n_eq,hi.width_eq,hi.rhs_eq,hi.q_eq,hi.u_eq,hi.v_eq,hi.w_eq,hi.base_eq]

theorem right_values (L : Layout) (s : MachineState) (hc : Cached L s) :
    (run rightAssignments s).indices 0=L.rhs ∧ (run rightAssignments s).indices 1=L.n ∧
      (run rightAssignments s).indices 15=L.wsource ∧ (run rightAssignments s).indices 16=reversedRight L := by
  simp [rightAssignments,run,applyAssignment,destination,value,hc.rhs_eq,hc.n_eq,hc.w_eq,hc.right_eq,hc.zero_eq]

theorem preparation_values (L : Layout) (s : MachineState) (hc : Cached L s) :
    (run preparationAssignments s).indices 0=L.n ∧ (run preparationAssignments s).indices 1=L.width ∧
      (run preparationAssignments s).indices 15=L.qsource ∧ (run preparationAssignments s).indices 16=L.vsource ∧
      (run preparationAssignments s).indices 17=preparationBase L := by
  simp [preparationAssignments,run,applyAssignment,destination,value,
    hc.n_eq,hc.width_eq,hc.q_eq,hc.v_eq,hc.prep_eq,hc.zero_eq]

theorem lift_values (L : Layout) (s : MachineState) (hc : Cached L s)
    (h15 : s.indices 15=NLAFFTClientBatchedGeneralQPreparationData.preparedBase L.n L.width (preparationBase L))
    (h16 : s.indices 16=NLAFFTClientBatchedGeneralQPreparationData.preparedBase L.n L.width (preparationBase L)+2*(L.width*(L.n-1))) :
    NLAFFTClientBatchedGeneralQLiftSetup.Inputs (liftLayout L) (run liftAssignments s) := by
  constructor <;> simp [liftAssignments,run,applyAssignment,destination,value,
    hc.n_eq,hc.width_eq,hc.rhs_eq,hc.base_eq,hc.right_eq,hc.plus_eq,hc.four_eq,hc.zero_eq,
    h15,h16,liftLayout,NLAFFTClientBatchedGeneralQPreparationData.matrixArena,Nat.mul_comm]

theorem setup_high (s : MachineState) (i : ℕ) (hi : 29000 ≤ i) :
    (run setupAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  simp only [setupAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst a <;>
    simp only [destination] <;> omega

theorem setting_high (a : List Assignment)
    (ha : a=rightAssignments ∨ a=preparationAssignments ∨ a=liftAssignments)
    (s : MachineState) (i : ℕ) (hi : 28800 ≤ i) : (run a s).indices i=s.indices i := by
  apply run_index_outside
  intro x hx
  rcases ha with rfl|rfl|rfl
  · simp only [rightAssignments,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with h|h|h|h <;> subst x <;> simp only [destination] <;> omega
  · simp only [preparationAssignments,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with h|h|h|h|h <;> subst x <;> simp only [destination] <;> omega
  · simp only [liftAssignments,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with h|h|h|h|h|h|h|h|h <;> subst x <;> simp only [destination] <;> omega

end NLAFFTClientBatchedGeneralQQuotientSetup
