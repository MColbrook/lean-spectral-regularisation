module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdRawFrontScanWork

@[expose] public section

/-! Actual constant-time allocation from discovered counts. The size of the
unused address gap is not traversed or cleared. Ordinary copied words and
the discovered counts derive every NodeInputs arena/encoding promise. -/

noncomputable section
set_option maxRecDepth 32768
namespace NLAPolynomialHalfGcdRawFrontAllocation
open DeterministicSpectralRegularisation NLANaturalIndexCode Polynomial
open NLAPolynomialHalfGcdRawFrontProgram NLAPolynomialHalfGcdRawFrontSetup
open NLAPolynomialHalfGcdRawFrontScan NLAPolynomialHalfGcdRunSpec

def allocatedBound (radix N M : ℕ) (f : Polynomial ℂ) : ℕ :=
  2*(N+M)+(10000*(radix+1))*(f.natDegree+1)^2

theorem allocate_inputs (radix N M arena : ℕ) (f g : Polynomial ℂ)
    (initial s : MachineState) (scan : Scanned radix N M arena f g initial s)
    (hN : initial.indices 2000 = N) (hM : initial.indices 2001 = M)
    (hA : initial.indices 2004 = arena) (hf : f ≠ 0) (hOrder : g.natDegree ≤ f.natDegree) :
    let a := prepared radix 6 7 (allocationAssignments radix) s
    execute (frontendProgram radix) 12 s = some a ∧
      NodeInputs radix (allocatedBound radix N M f) f g {a with pc := 0} ∧
      a.indices 1590 = 0 ∧ a.indices 2016 = f.natDegree+1 ∧
      a.indices 2017 = (if g = 0 then 0 else g.natDegree+1) ∧
      a.indices 2020 = arena+allocatedBound radix N M f+39*(f.natDegree+1) ∧
      a.memory = s.memory ∧ a.registers = s.registers ∧
      (∀ i,2050 ≤ i → a.indices i = s.indices i) := by
  dsimp only
  let a := prepared radix 6 7 (allocationAssignments radix) s
  obtain ⟨_,_,_,_,a0,z0,_,_,_,_,front0,_,_,_,_,_⟩ := initial_values initial
  have zeroS : s.indices 2005 = 0 := (scan.high_indices _ (by decide)).trans z0
  have arenaS : s.indices 2004 = arena := (scan.high_indices _ (by decide)).trans (a0.trans hA)
  have frontS : s.indices 2010 = 2*(N+M) :=
    (scan.high_indices _ (by decide)).trans (by simpa only [hN,hM] using front0)
  obtain ⟨countF,countG,_,_,_,boundA,stackA,cacheF,cacheG,_,_,endA,cursorA⟩ :=
    allocation_values radix {s with pc := 0} zeroS
  have countA : a.indices 1500 = f.natDegree+1 := countF.trans scan.first_count
  have secondA : a.indices 1501 = s.indices 1501 := countG
  have keepA (i : ℕ) (hi : ∀ x ∈ allocationAssignments radix,i ≠ destination x) :
      a.indices i = s.indices i := prepared_index radix 6 7 (allocationAssignments radix) s i hi
  have ptrF : a.indices 1502 = 0 := by
    apply Eq.trans (keepA _ ?_) scan.first_pointer
    simp [allocationAssignments,destination]
  have ptrG : a.indices 1503 = 2*N := by
    apply Eq.trans (keepA _ ?_) scan.second_pointer
    simp [allocationAssignments,destination]
  have baseA : a.indices 1600 = arena := by
    apply Eq.trans (keepA _ ?_) scan.arena_base
    simp [allocationAssignments,destination]
  have frontA : a.indices 1601 = 2*(N+M) := by
    apply Eq.trans (keepA _ ?_) scan.frontier
    simp [allocationAssignments,destination]
  have stack : a.indices 1605 = arena+allocatedBound radix N M f := by
    exact stackA.trans (by rw [arenaS,frontS,scan.first_count];rfl)
  have memoryA : a.memory = s.memory := prepared_memory _ _ _ _ _
  have input : NodeInputs radix (allocatedBound radix N M f) f g {a with pc := 0} := {
    pc := rfl,first_nonzero := hf,degree_order := hOrder,first_count := countA,
    second_count := by rw [secondA,←scan.first_count];exact scan.count_order,
    second_support := by
      change g.degree < (a.indices 1501 : WithBot ℕ)
      rw [secondA,scan.second_count]
      split_ifs with hg
      · simp [hg]
      · exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self g.natDegree),
    first_before := by
      change a.indices 1502+2*(f.natDegree+1) ≤ a.indices 1601
      rw [ptrF,frontA]
      have h := scan.first_bound
      rw [scan.first_count] at h
      omega,
    second_before := by
      change a.indices 1503+2*a.indices 1501 ≤ a.indices 1601
      rw [ptrG,secondA,frontA]
      have h := scan.second_bound
      omega,
    first_words := by
      intro i hi
      change NLAPolynomialDegree.readComplex a.memory (a.indices 1600+a.indices 1502) i = _
      rw [memoryA,baseA,ptrF,Nat.add_zero]
      exact scan.first_words i (hi.trans_le (by simpa only [scan.first_count] using scan.first_bound)),
    second_words := by
      intro i hi
      change NLAPolynomialDegree.readComplex a.memory (a.indices 1600+a.indices 1503) i = _
      rw [memoryA,baseA,ptrG]
      exact scan.second_words i (hi.trans_le (by simpa only [secondA] using scan.second_bound)),
    arena_room := by
      change a.indices 1600+a.indices 1601+(10000*(radix+1))*(f.natDegree+1)^2 ≤ a.indices 1605
      rw [baseA,frontA,stack]
      simp only [allocatedBound,Nat.add_assoc,le_refl],
    encoded_room := by
      change a.indices 1601+(10000*(radix+1))*(f.natDegree+1)^2 ≤ allocatedBound radix N M f
      rw [frontA]
      exact le_rfl }
  refine ⟨setup_execution radix 6 7 (allocationAssignments radix) (by decide) rfl s scan.pc,
    input,cursorA,cacheF.trans scan.first_count,cacheG.trans scan.second_count,?_,memoryA,
    prepared_registers _ _ _ _ _,?_⟩
  · exact endA.trans (by rw [arenaS,frontS,scan.first_count];rfl)
  · intro i hi
    exact setup_high_frame radix 6 7 (allocationAssignments radix) s (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) i hi

end NLAPolynomialHalfGcdRawFrontAllocation
end
