module

public import SpectralRegularisation.Implementation.LocalIterationPolynomialJetProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLALocalIterationPolynomialJetMetadata
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLALocalIterationPolynomialJetProgram

structure Cache (N m p q B : ℕ) (s : MachineState) : Prop where
  count : s.indices 99000=N
  queries : s.indices 99001=m
  polynomial : s.indices 99015=p
  nodes : s.indices 99016=q
  arena : s.indices 99017=B
  derivative_count : s.indices 99002=N-1
  derivative_end : s.indices 99019=derivativeEnd N B
  zero : s.indices 99090=0
  one : s.indices 99091=1
  two : s.indices 99092=2
  factor : s.indices 99093=134*32+24

def cacheAddresses : List ℕ := [99000,99001,99015,99016,99017,99002,99019,99090,99091,99092,99093]

theorem Cache.transfer {N m p q B : ℕ} {s t : MachineState} (h : Cache N m p q B s)
    (hFrame : ∀ i,99000 ≤ i → t.indices i=s.indices i) : Cache N m p q B t :=
  ⟨(hFrame _ (by decide)).trans h.count,(hFrame _ (by decide)).trans h.queries,
    (hFrame _ (by decide)).trans h.polynomial,(hFrame _ (by decide)).trans h.nodes,
    (hFrame _ (by decide)).trans h.arena,(hFrame _ (by decide)).trans h.derivative_count,
    (hFrame _ (by decide)).trans h.derivative_end,(hFrame _ (by decide)).trans h.zero,
    (hFrame _ (by decide)).trans h.one,(hFrame _ (by decide)).trans h.two,
    (hFrame _ (by decide)).trans h.factor⟩

theorem Cache.run_preserved {N m p q B : ℕ} {s : MachineState} (h : Cache N m p q B s)
    (args : List Assignment) (hout : ∀ a∈args,destination a ∉ cacheAddresses) :
    Cache N m p q B (run args s) := by
  have frame (i : ℕ) (hi : i ∈ cacheAddresses) : (run args s).indices i=s.indices i := by
    apply run_index_outside
    intro a ha he
    exact hout a ha (he ▸ hi)
  exact ⟨(frame _ (by simp [cacheAddresses])).trans h.count,
    (frame _ (by simp [cacheAddresses])).trans h.queries,
    (frame _ (by simp [cacheAddresses])).trans h.polynomial,
    (frame _ (by simp [cacheAddresses])).trans h.nodes,
    (frame _ (by simp [cacheAddresses])).trans h.arena,
    (frame _ (by simp [cacheAddresses])).trans h.derivative_count,
    (frame _ (by simp [cacheAddresses])).trans h.derivative_end,
    (frame _ (by simp [cacheAddresses])).trans h.zero,
    (frame _ (by simp [cacheAddresses])).trans h.one,
    (frame _ (by simp [cacheAddresses])).trans h.two,
    (frame _ (by simp [cacheAddresses])).trans h.factor⟩

theorem cache_values (s : MachineState) :
    Cache (s.indices 0) (s.indices 1) (s.indices 15) (s.indices 16) (s.indices 17)
      (run cacheAssignments s) ∧
    (run cacheAssignments s).indices 0=s.indices 0 ∧
    (run cacheAssignments s).indices 15=s.indices 15 ∧
    (run cacheAssignments s).indices 16=s.indices 17 := by
  constructor
  · constructor <;> simp [run,cacheAssignments,applyAssignment,destination,value,derivativeEnd]
  · simp [run,cacheAssignments,applyAssignment,destination,value]

theorem first_values {N m p q B : ℕ} {s : MachineState} (h : Cache N m p q B s) :
    Cache N m p q B (run firstAssignments s) ∧
    (run firstAssignments s).indices 0=N ∧ (run firstAssignments s).indices 1=m ∧
    (run firstAssignments s).indices 15=p ∧ (run firstAssignments s).indices 16=q ∧
    (run firstAssignments s).indices 17=derivativeEnd N B := by
  constructor
  · exact h.run_preserved _ (by simp [firstAssignments,destination,cacheAddresses])
  · simp [run,firstAssignments,applyAssignment,destination,value,
      h.count,h.queries,h.polynomial,h.nodes,h.derivative_end,h.zero]

theorem second_values {N m p q B : ℕ} {s : MachineState} (h : Cache N m p q B s)
    (hLeaves : s.indices 2605=2^Nat.clog 2 m)
    (hFront : s.indices 2616=NLAFFTClientMultipointAllocationResult.compactFront 32 m (derivativeEnd N B))
    (hOut : s.indices 2636=valueBase N m B) :
    Cache N m p q B (run secondAssignments s) ∧
    (run secondAssignments s).indices 99020=valueBase N m B ∧
    (run secondAssignments s).indices 99021=firstEnd N m B ∧
    (run secondAssignments s).indices 0=N-1 ∧ (run secondAssignments s).indices 1=m ∧
    (run secondAssignments s).indices 15=B ∧ (run secondAssignments s).indices 16=q ∧
    (run secondAssignments s).indices 17=firstEnd N m B := by
  constructor
  · exact h.run_preserved _ (by simp [secondAssignments,destination,cacheAddresses])
  · simp [run,secondAssignments,applyAssignment,destination,value,
      hLeaves,hFront,hOut,h.count,h.derivative_count,h.queries,h.arena,h.nodes,h.zero,h.two,h.factor,
      firstEnd,NLAFFTClientMultipointAllocationResult.arenaEnd,
      NLAFFTClientPolynomialMultipointLayout.workspaceEnd,
      NLAFFTClientPolynomialMultipointLayout.globalSize]

theorem return_values {N m p q B : ℕ} {s : MachineState} (h : Cache N m p q B s)
    (hValue : s.indices 99020=valueBase N m B)
    (hLeaves : s.indices 2605=2^Nat.clog 2 m)
    (hFront : s.indices 2616=NLAFFTClientMultipointAllocationResult.compactFront 32 m (firstEnd N m B))
    (hOut : s.indices 2636=derivativeBase N m B) :
    (run returnAssignments s).indices 0=m ∧
    (run returnAssignments s).indices 15=valueBase N m B ∧
    (run returnAssignments s).indices 16=derivativeBase N m B ∧
    (run returnAssignments s).indices 17=finalEnd N m B := by
  simp [run,returnAssignments,applyAssignment,destination,value,
    hValue,hLeaves,hFront,hOut,h.derivative_count,h.queries,h.zero,h.two,h.factor,
    finalEnd,NLAFFTClientMultipointAllocationResult.arenaEnd,
    NLAFFTClientPolynomialMultipointLayout.workspaceEnd,
    NLAFFTClientPolynomialMultipointLayout.globalSize]

end NLALocalIterationPolynomialJetMetadata
end
