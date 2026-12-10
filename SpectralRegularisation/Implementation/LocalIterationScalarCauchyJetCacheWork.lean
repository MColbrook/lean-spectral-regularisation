module

public import SpectralRegularisation.Implementation.LocalIterationScalarCauchyJetDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLALocalIterationScalarCauchyJetCache
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLALocalIterationScalarCauchyJetProgram

structure Cache (n m poles left right q B : ℕ) (s : MachineState) : Prop where
  count : s.indices 112000=n
  queries : s.indices 112001=m
  poles : s.indices 112015=poles
  left : s.indices 112016=left
  right : s.indices 112017=right
  query : s.indices 112018=q
  arena : s.indices 112031=B
  zero : s.indices 112090=0
  two : s.indices 112092=2

def cacheAddresses : List ℕ := [112000,112001,112015,112016,112017,112018,112031,112090,112092]

theorem Cache.transfer {n m poles left right q B : ℕ} {s t : MachineState}
    (h : Cache n m poles left right q B s)
    (hFrame : ∀ i,112000 ≤ i → i<112200 → t.indices i=s.indices i) :
    Cache n m poles left right q B t :=
  ⟨(hFrame _ (by decide) (by decide)).trans h.count,
    (hFrame _ (by decide) (by decide)).trans h.queries,
    (hFrame _ (by decide) (by decide)).trans h.poles,
    (hFrame _ (by decide) (by decide)).trans h.left,
    (hFrame _ (by decide) (by decide)).trans h.right,
    (hFrame _ (by decide) (by decide)).trans h.query,
    (hFrame _ (by decide) (by decide)).trans h.arena,
    (hFrame _ (by decide) (by decide)).trans h.zero,
    (hFrame _ (by decide) (by decide)).trans h.two⟩

theorem Cache.after_setup {n m poles left right q B : ℕ} {s : MachineState}
    (h : Cache n m poles left right q B s) (args : List Assignment)
    (hout : ∀ a∈args,destination a ∉ cacheAddresses) :
    Cache n m poles left right q B (run args s) := by
  have frame (i : ℕ) (hi : i ∈ cacheAddresses) : (run args s).indices i=s.indices i := by
    apply run_index_outside
    intro a ha he
    exact hout a ha (he ▸ hi)
  exact ⟨(frame _ (by simp [cacheAddresses])).trans h.count,
    (frame _ (by simp [cacheAddresses])).trans h.queries,
    (frame _ (by simp [cacheAddresses])).trans h.poles,
    (frame _ (by simp [cacheAddresses])).trans h.left,
    (frame _ (by simp [cacheAddresses])).trans h.right,
    (frame _ (by simp [cacheAddresses])).trans h.query,
    (frame _ (by simp [cacheAddresses])).trans h.arena,
    (frame _ (by simp [cacheAddresses])).trans h.zero,
    (frame _ (by simp [cacheAddresses])).trans h.two⟩

theorem save_values (s : MachineState) :
    Cache (s.indices 0) (s.indices 1) (s.indices 15) (s.indices 16)
      (s.indices 17) (s.indices 18) (s.indices 31) (run saveAssignments s) ∧
    NLAFFTClientScalarCauchyNumeratorSetup.Inputs (s.indices 0) (s.indices 15)
      (s.indices 16) (s.indices 17) (s.indices 31) (run saveAssignments s) := by
  constructor <;> constructor <;>
    simp [run,saveAssignments,applyAssignment,destination,NLANaturalIndexCode.value]

theorem numerator_values {n m poles left right q B : ℕ} {s : MachineState}
    (h : Cache n m poles left right q B s) (Q N E : ℕ)
    (hCap : s.indices 3114=capacity n) (hQ : s.indices 3115=Q)
    (hN : s.indices 3116=N) (hE : s.indices 3120=E) :
    Cache n m poles left right q B (run numeratorJetAssignments s) ∧
    (run numeratorJetAssignments s).indices 112010=capacity n ∧
    (run numeratorJetAssignments s).indices 112011=Q ∧
    (run numeratorJetAssignments s).indices 112012=N ∧
    (run numeratorJetAssignments s).indices 112013=E ∧
    (run numeratorJetAssignments s).indices 0=capacity n ∧
    (run numeratorJetAssignments s).indices 1=m ∧
    (run numeratorJetAssignments s).indices 15=N ∧
    (run numeratorJetAssignments s).indices 16=q ∧
    (run numeratorJetAssignments s).indices 17=E := by
  constructor
  · exact h.after_setup _ (by simp [numeratorJetAssignments,destination,cacheAddresses])
  · simp [run,numeratorJetAssignments,applyAssignment,destination,NLANaturalIndexCode.value,
      hCap,hQ,hN,hE,h.zero,h.queries,h.query]

end NLALocalIterationScalarCauchyJetCache
end
