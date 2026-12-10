module

public import SpectralRegularisation.Implementation.RootBatchMomentColumnIndexWork
public import SpectralRegularisation.Implementation.RootBatchMomentColumnStepWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation
open scoped BigOperators
theorem pair_source_header_private {k : ℕ} (member : k∈pairMomentSourceHeaders) (no : k≠192406) :
    pairMomentIndexPrivate (some k)=false ∧ k≠192430 := by
  simp only [pairMomentSourceHeaders,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp_all [pairMomentIndexPrivate,momentArenaIndexPrivate]
structure MomentColumnPrefix (a : MachineState) (n : ℕ)
    (U : ℕ→ℕ→ℂ) (X : ℕ→ℂ) (j : ℕ) (s : MachineState) : Prop where
  count : s.indices 192406=j
  front : s.indices 31=a.indices 31+j*(4*n+2)
  indices : ∀ k,pairMomentIndexPrivate (some k)=false → k≠192406 → k≠192430 → s.indices k=a.indices k
  registers : ∀ k,momentArenaRealPrivate (some k)=false → s.registers k=a.registers k
  original : ∀ x,x<a.indices 31 → pairMomentReadSafe a x → s.memory x=a.memory x
  done : ∀ i,i<j → NLAPolynomialDegree.readComplex s.memory (momentColumnAddress a i) 0=
    (8:ℂ)*(∑ r∈Finset.range n,star (U i r)*X r)
theorem MomentColumnPrefix.operands {a s : MachineState} {n j : ℕ}
    {U : ℕ→ℕ→ℂ} {X : ℕ→ℂ} {labels positions : ℕ→ℕ}
    (inv : MomentColumnPrefix a n U X j s)
    (d : PairMomentOperands (momentColumnState a j) n (U j) X labels positions)
    (safe : PairMomentSourceSafe (momentColumnState a j) n labels positions) :
    PairMomentOperands s n (U j) X labels positions := by
  apply d.transport_readonly safe
  · intro k member
    by_cases equal : k=192406
    · subst k
      simpa [momentColumnState] using inv.count
    · obtain ⟨outside,noScratch⟩:=pair_source_header_private member equal
      simpa [momentColumnState,Function.update_apply,equal] using inv.indices k outside equal noScratch
  · change a.indices 31≤s.indices 31
    rw [inv.front];omega
  · intro x hx good
    apply inv.original x hx
    simpa [pairMomentReadSafe,momentColumnState,Function.update_apply] using good
theorem MomentColumnPrefix.address {a s : MachineState} {n j : ℕ}
    {U : ℕ→ℕ→ℂ} {X : ℕ→ℂ} (inv : MomentColumnPrefix a n U X j s) :
    pairMomentAddress s=momentColumnAddress a j := by
  have same (k : ℕ) (member : k∈[192100,192101,190345,192407,190436,192408,192400,192401,192405]) :
      s.indices k=a.indices k := by
    apply inv.indices k
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>decide +kernel
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at member;omega
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at member;omega
  rw [moment_column_address]
  simp only [pairMomentAddress,fineMomentFeatureId,coarseMomentFeatureId,
    same 192100 (by simp),same 192101 (by simp),same 190345 (by simp),same 192407 (by simp),
    same 190436 (by simp),same 192408 (by simp),same 192400 (by simp),same 192401 (by simp),
    same 192405 (by simp),inv.count]
#print axioms pair_source_header_private
#print axioms MomentColumnPrefix.operands
#print axioms MomentColumnPrefix.address
end NLARootBatch.MomentConstruction
end
