module

public import SpectralRegularisation.Implementation.RootTerminalNominalVectorWork
public import SpectralRegularisation.Implementation.RootBatchReferenceActualDualScalesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLARootIndividualReference NLAPolynomialDegree
  NLARootTerminalNominal NLAFFTClientCauchyDenseCanonicalData

theorem shifted_read (memory : ℕ→ℝ) (source offset j : ℕ) :
    NLAPolynomialDegree.readComplex memory (source+2*offset) j=NLAPolynomialDegree.readComplex memory source (offset+j) := by
  apply Complex.ext <;> simp only [NLAPolynomialDegree.readComplex] <;> congr 1 <;> omega

/-- Read one complete, ordinary right eigenvector column of the original
physical row-major X matrix into contiguous complex words. -/
theorem pack_right_column {n : ℕ} (i : Fin n) (s : MachineState) (pc : s.pc=0)
    (dim : s.indices 129000=n) (src : s.indices 129001=s.indices 120002+2*i.val)
    (stride : s.indices 129004=n) (dst : s.indices 129002=s.indices 178120)
    (room : s.indices 120002+2*i.val+n*(2*n)≤s.indices 178120) :
    ∃ t f, execute gatherProgram t s=some f ∧ Halted gatherProgram f ∧ t≤28*n+33 ∧
      (∀ j : Fin n, NLAPolynomialDegree.readComplex f.memory (s.indices 178120) j.val=physicalX n s j i) ∧
      (∀ a, a<s.indices 178120 ∨ s.indices 178120+2*n≤a → f.memory a=s.memory a) ∧
      (∀ j, 129000 ≤ j → f.indices j=s.indices j) ∧
      (∀ j, 129000 ≤ j → f.registers j=s.registers j) := by
  obtain ⟨t,f,ex,hh,cost,words,mem,ix,rx⟩:=gather_correct s pc
    (by rw [stride];have h:=i.isLt;omega) (by rwa [dim,src,stride,dst])
  rw [dim] at cost words mem
  rw [src,stride,dst] at words
  rw [dst] at mem
  refine ⟨t,f,ex,hh,cost,?_,mem,ix,rx⟩
  intro j
  rw [words j.val j.isLt,shifted_read]
  simp only [physicalX,rawMatrix,Nat.add_comm,Nat.mul_comm]

/-- The adjoint-left source is one original W row, conjugated entrywise
and divided by its actual positive dyadic normalization factor. The gather,
conjugation and division all contribute to the stated clock. -/
theorem pack_left_column {n : ℕ} (i : Fin n) (s : MachineState) (pc : s.pc=0)
    (a : ℝ) (positive : 0<a) (factor : 2*s.registers 129001=a)
    (dim : s.indices 129000=n) (src : s.indices 129001=s.indices 120003+2*(i.val*n))
    (stride : s.indices 129004=1) (dst : s.indices 129003=s.indices 178120)
    (room : s.indices 120003+2*(i.val*n)+2*n≤s.indices 129002)
    (spaced : s.indices 129002+2*n≤s.indices 178120) :
    ∃ t f, execute vectorProgram t s=some f ∧ Halted vectorProgram f ∧ t≤83*n+57 ∧
      (∀ j : Fin n, NLAPolynomialDegree.readComplex f.memory (s.indices 178120) j.val=star (physicalW n s i j)/(a:ℂ)) ∧
      (∀ x, (x<s.indices 129002 ∨ s.indices 129002+2*n≤x) →
        (x<s.indices 178120 ∨ s.indices 178120+2*n≤x) → f.memory x=s.memory x) ∧
      (∀ j, 129000 ≤ j → f.indices j=s.indices j) ∧
      (∀ j, 129000 ≤ j → f.registers j=s.registers j) := by
  obtain ⟨t,f,ex,hh,cost,words,mem,ix,rx⟩:=vector_correct s pc (by linarith) (by rw [stride])
    (by rw [dim,src,stride];simpa [Nat.mul_comm] using room) (by rwa [dim,dst])
  rw [dim] at cost words mem
  rw [src,stride,dst,factor] at words
  rw [dst] at mem
  refine ⟨t,f,ex,hh,cost,?_,mem,ix,rx⟩
  intro j
  rw [words j.val j.isLt,shifted_read]
  simp only [Nat.mul_one,physicalW,rawMatrix,Nat.mul_comm]

end NLARootBatch.ReferenceTransport
end
