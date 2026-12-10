module

public import SpectralRegularisation.Implementation.RootSeedCoefficientMatrixDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedCoefficientMatrixMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode

theorem upper_phase (q R : ℕ) (initial a : MachineState) (hL : Layout q R initial)
    (hA : Allocated q R initial a) (hMem : a.memory=initial.memory)
    (hForeign : ForeignFrame initial a)
    (hTop : NLAPolynomialDegree.readComplex initial.memory (initial.indices 26) (initial.indices 0)=1) :
    ∃ ticks u, execute NLARootSeedCoefficientUpperMachine.coefficientUpperProgram ticks
      {run upperAssignments {a with pc:=0} with pc:=0}=some u ∧
      Halted NLARootSeedCoefficientUpperMachine.coefficientUpperProgram u ∧
      ticks ≤ 150*(initial.indices 0+1)^2 ∧
      LocalData q R initial u (productBase q R initial) := by
  let b := run upperAssignments {a with pc:=0}
  have hv := upper_values (hA.pc_transfer 0)
  have h0 : b.indices 0=initial.indices 0 := hv.1
  have hP : b.indices 15=initial.indices 26 := hv.2.1
  have hRev : b.indices 16=reverseBase q R initial := hv.2.2.1
  have hT : b.indices 17=upperBase q R initial := hv.2.2.2
  have hMemB : b.memory=initial.memory := (run_memory upperAssignments {a with pc:=0}).trans hMem
  have hSepR : b.indices 15+2*(b.indices 0+1) ≤ b.indices 16 := by
    rw [h0,hP,hRev]
    exact hL.polynomial_end
  have hSepT : b.indices 16+2*(b.indices 0+1) ≤ b.indices 17 := by
    rw [h0,hRev,hT]
    exact (reverse_before_upper q R initial).le
  obtain ⟨ticks,u,he,hh,ht,ho⟩ :=
    NLARootSeedCoefficientUpperMachine.coefficientUpperProgram_correct {b with pc:=0}
      rfl hSepR hSepT
  have hTopB : NLAPolynomialDegree.readComplex b.memory (b.indices 15) (initial.indices 0)=1 := by
    rw [hMemB,hP]
    exact hTop
  have hUnit := computed_upper_isUnit (initial.indices 0) {b with pc:=0} u h0 ho.data hTopB
  refine ⟨ticks,u,he,hh,by simpa only [h0] using ht,?_⟩
  constructor
  · apply (setters_allocated (hA.pc_transfer 0) upperAssignments (by simp)).preserved
    intro i hi hj
    exact ho.data.indices i (by omega)
  · intro row hr col hc
    have hw := ho.data.upper_values row (by simpa only [h0] using hr) col
      (by simpa only [h0] using hc)
    simpa only [h0,hT,hP,hMemB] using hw
  · simpa only [hT] using hUnit
  · intro addr ha
    have hOut : NLARootSeedCoefficientUpperMachine.Outside {b with pc:=0} addr := by
      unfold NLARootSeedCoefficientUpperMachine.Outside
      change (addr < b.indices 16 ∨ b.indices 16+2*(b.indices 0+1) ≤ addr) ∧
        (addr < b.indices 17 ∨ b.indices 17+2*(b.indices 0*b.indices 0) ≤ addr)
      rw [h0,hRev,hT]
      dsimp [productBase,upperBase] at ha ⊢
      omega
    exact (ho.data.outside addr hOut).trans (congrFun hMemB addr)
  · constructor
    · intro i hi
      exact (ho.data.indices i (by omega)).trans
        ((setters_high q R upperAssignments (by simp) {a with pc:=0} i hi).trans
          (hForeign.indices i hi))
    · intro i hi
      exact (ho.data.reals i hi).trans
        ((congrFun (run_reals upperAssignments {a with pc:=0}) i).trans (hForeign.reals i hi))

end NLARootSeedCoefficientMatrixMachine
end
