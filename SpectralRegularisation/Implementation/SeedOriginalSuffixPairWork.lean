module

public import SpectralRegularisation.Implementation.SeedOriginalSuffixProgramWork

@[expose] public section

/-! Actual first two stages of the fixed suffix. S and its inverse are
constructed internally; no initialized S, unit proof or execution trace is
a runtime input. Unit follows from the generated lower zeros/diagonal ones. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedOriginalSuffixPair
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLAComplexSelectionMemory

theorem pair_execution (q R : ℕ) (kernel : Program) (C : ℝ) (hq : 2 ≤ q) (hC : 0 ≤ C)
    (hBackend : NLAExternalUniformInverseBackend.StandaloneSpec kernel q R 3 C)
    (initial : MachineState) (hn : 2 ≤ initial.indices 0)
    (hT : initial.indices 91080+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hV : initial.indices 91081+2*initial.indices 0 ≤ initial.indices 31)
    (hDiv : ∀ i j : Fin (initial.indices 0),i < j →
      word initial.memory (initial.indices 91081) j.val-
        word initial.memory (initial.indices 91080) (i.val*initial.indices 0+i.val)≠0) :
    ∃ a b s inv,ChainExecution [
        NLASeedTriangularSubstitutionAllocatedProgram.allocatedProgram,
        NLASeedTriangularInverseProgram.inverseProgram q R kernel] initial (a+1+(b+1+0)) inv ∧
      a ≤ 300*(initial.indices 0+1)^3 ∧ (b:ℝ) ≤ (C+71)*((initial.indices 0:ℝ)+1)^3 ∧
      NLASeedTriangularSubstitutionAllocated.Result initial s ∧ NLASeedTriangularInverse.Result q R s inv := by
  obtain ⟨a,s,heS,hhS,hpcS,hClockS,hSRaw⟩:=
    NLASeedTriangularSubstitutionAllocated.allocatedProgram_correct {initial with pc:=0} rfl hT hV hDiv
  have hS : NLASeedTriangularSubstitutionAllocated.Result initial s :=
    hSRaw.pc_transfer initial.pc s.pc
  have hS0 : NLASeedTriangularSubstitutionAllocated.Result initial {s with pc:=0} :=
    hS.pc_transfer initial.pc 0
  obtain ⟨b,inv,heI,hhI,hpcI,hClockI,hIRaw⟩:=
    NLASeedTriangularInverse.inverse_after_substitution q R kernel C hq hC hBackend
      initial {s with pc:=0} hS0 rfl hn
  have hI : NLASeedTriangularInverse.Result q R s inv := hIRaw.pc_transfer s.pc inv.pc
  refine ⟨a,b,s,inv,?_,hClockS,hClockI,hS,hI⟩
  exact ChainExecution.cons _ _ initial s inv a (b+1+0) heS hhS
    (ChainExecution.cons _ [] s inv inv b 0 heI hhI (ChainExecution.nil inv))

theorem dimension {q R : ℕ} {initial s inv : MachineState}
    (hS : NLASeedTriangularSubstitutionAllocated.Result initial s)
    (hI : NLASeedTriangularInverse.Result q R s inv) : inv.indices 0=initial.indices 0 :=
  hI.dimension.trans hS.dimension

theorem metadata {q R : ℕ} {initial s inv : MachineState}
    (hS : NLASeedTriangularSubstitutionAllocated.Result initial s)
    (hI : NLASeedTriangularInverse.Result q R s inv) (i : ℕ)
    (hi : 15 ≤ i) (hj : i ≤ 35) (h31 : i≠31) : inv.indices i=initial.indices i :=
  (hI.metadata i hi hj h31).trans (hS.metadata i hi hj h31)

theorem high_indices {q R : ℕ} {initial s inv : MachineState}
    (hS : NLASeedTriangularSubstitutionAllocated.Result initial s)
    (hI : NLASeedTriangularInverse.Result q R s inv) (i : ℕ)
    (hi : 90000 ≤ i) (hj : i < 100000 ∨ 102000 ≤ i) (hS' : i≠91082) (hI' : i≠91083) :
    inv.indices i=initial.indices i :=
  (hI.high_indices i hi (by rcases hj with hj|hj <;> omega) hI').trans (hS.high_indices i hi hj hS')

theorem frontier_mono {q R : ℕ} {initial s inv : MachineState}
    (hS : NLASeedTriangularSubstitutionAllocated.Result initial s)
    (hI : NLASeedTriangularInverse.Result q R s inv) : initial.indices 31 ≤ inv.indices 31 :=
  hS.frontier_mono.trans hI.frontier_mono

theorem prefix_memory {q R : ℕ} {initial s inv : MachineState}
    (hS : NLASeedTriangularSubstitutionAllocated.Result initial s)
    (hI : NLASeedTriangularInverse.Result q R s inv) (x : ℕ) (hx : x < initial.indices 31) :
    inv.memory x=initial.memory x :=
  (hI.prefix x (hx.trans_le hS.frontier_mono)).trans (hS.prefix x hx)

theorem source_span {q R : ℕ} {initial s inv : MachineState}
    (hS : NLASeedTriangularSubstitutionAllocated.Result initial s)
    (hI : NLASeedTriangularInverse.Result q R s inv) (pointer : ℕ)
    (hPointer : inv.indices pointer=initial.indices pointer)
    (hSpan : initial.indices pointer+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31) :
    inv.indices pointer+2*(inv.indices 0*inv.indices 0) ≤ inv.indices 31 := by
  rw [hPointer,dimension hS hI]
  exact hSpan.trans (frontier_mono hS hI)

theorem basis_span {q R : ℕ} {initial s inv : MachineState}
    (hS : NLASeedTriangularSubstitutionAllocated.Result initial s)
    (hI : NLASeedTriangularInverse.Result q R s inv) :
    inv.indices 91082+2*(inv.indices 0*inv.indices 0) ≤ inv.indices 31 := by
  rw [hI.basis_pointer,hI.dimension]
  exact hS.basis_span.trans hI.frontier_mono

end NLASeedOriginalSuffixPair
end
