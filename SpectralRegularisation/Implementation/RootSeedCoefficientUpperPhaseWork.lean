module

public import SpectralRegularisation.Implementation.RootSeedCoefficientUpperReverseWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedCoefficientUpperMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootSeedKrylovMachine

theorem upper_phase (initial r : MachineState) (h : ReverseData initial r)
    (hSep : initial.indices 16+2*(initial.indices 0+1) ≤ initial.indices 17) :
    ∃ ticks u, execute NLARootSeedToeplitzMachine.upperProgram ticks
      {run upperAssignments {r with pc:=0} with pc:=0}=some u ∧
      Halted NLARootSeedToeplitzMachine.upperProgram u ∧
      ticks ≤ 100*(initial.indices 0+1)^2 ∧ Data initial u := by
  let b := run upperAssignments {r with pc:=0}
  have hv := upper_values (h.cache.pc_transfer 0)
  have h0 : b.indices 0=initial.indices 0 := hv.1
  have h15 : b.indices 15=initial.indices 16 := hv.2.1
  have h16 : b.indices 16=initial.indices 17 := hv.2.2
  have hMem : b.memory=r.memory := run_memory upperAssignments {r with pc:=0}
  have hSep' : b.indices 15+2*b.indices 0 ≤ b.indices 16 := by
    rw [h0,h15,h16]
    omega
  obtain ⟨ticks,u,he,hh,ht,ho⟩ :=
    NLARootSeedToeplitzMachine.upperProgram_correct {b with pc:=0} rfl hSep'
  have hSpan : SpanFrame r u (initial.indices 17) (initial.indices 0*initial.indices 0) := by
    intro addr ha
    exact (ho.outside addr (by simpa only [h0,h16] using ha)).trans (congrFun hMem addr)
  refine ⟨ticks,u,he,hh,by simpa only [h0] using ht,?_⟩
  constructor
  · apply (setters_preserve_cache (h.cache.pc_transfer 0) upperAssignments (by simp)).preserved
    intro i hi hj
    exact ho.indices i (by omega)
  · intro j hj
    exact (span_read r u (initial.indices 17) (initial.indices 0*initial.indices 0)
      (initial.indices 16) (initial.indices 0+1) hSpan (Or.inl hSep) j (by omega)).trans
        (h.values j hj)
  · intro row hr col hc
    have hr' : row < b.indices 0 := by simpa only [h0] using hr
    have hc' : col < b.indices 0 := by simpa only [h0] using hc
    have hWords := ho.words row col hr' hc'
    have hu : NLAPolynomialDegree.readComplex u.memory (initial.indices 17)
        (initial.indices 0*row+col)=
        if row ≤ col then NLAPolynomialDegree.readComplex r.memory (initial.indices 16)
          (col-row) else 0 := by
      simpa only [h0,h15,h16,hMem] using hWords
    rw [hu]
    split_ifs with hij
    · rw [h.values (col-row) (by omega)]
      congr 1
      omega
    · rfl
  · intro addr ha
    exact (hSpan addr ha.2).trans (h.outside addr ha.1)
  · intro i hi
    exact (ho.indices i (by omega)).trans
      ((setters_high upperAssignments (by simp) {r with pc:=0} i hi).trans (h.indices i hi))
  · intro i hi
    exact (ho.reals i hi).trans
      ((congrFun (run_reals upperAssignments {r with pc:=0}) i).trans (h.reals i hi))

end NLARootSeedCoefficientUpperMachine
end
