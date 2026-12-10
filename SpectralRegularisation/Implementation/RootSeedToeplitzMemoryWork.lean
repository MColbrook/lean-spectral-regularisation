module

public import SpectralRegularisation.Implementation.RootSeedToeplitzSetupWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedToeplitzMachine
open DeterministicSpectralRegularisation NLAPolynomialDegree NLARootSeedKrylovMachine

theorem read_shift (memory : ℕ → ℝ) (base offset i : ℕ) :
    readComplex memory (base+2*offset) i=readComplex memory base (offset+i) :=by
  have h0 : base+2*offset+2*i=base+2*(offset+i):=by ring
  have h1 : base+2*offset+2*i+1=base+2*(offset+i)+1:=by omega
  simp only [readComplex,h0,h1]

theorem row_end_eq (N target j : ℕ) (hj : j ≤ N) :
    target+2*(N*j+j)+2*(N-j)=target+2*(N*(j+1)) :=by
  simp only [Nat.mul_add,Nat.mul_one]
  omega

theorem row_frame_other (N target j : ℕ) (s f : MachineState)
    (hf : SpanFrame s f (target+2*(N*j+j)) (N-j))
    (hj : j ≤ N) (row col : ℕ) (hc : col < N) (hrj : row ≠ j) :
    readComplex f.memory target (N*row+col)=readComplex s.memory target (N*row+col) :=by
  have hOutside : target+2*(N*row+col)+1 < target+2*(N*j+j) ∨
      target+2*(N*j+j)+2*(N-j) ≤ target+2*(N*row+col) :=by
    by_cases hlt : row < j
    · have hFlat : N*row+col < N*j :=by
        calc
          _ < N*row+N:=Nat.add_lt_add_left hc _
          _=N*(row+1):=by ring
          _ ≤ N*j:=Nat.mul_le_mul_left _ (by omega)
      exact Or.inl (by omega)
    · have hFlat : N*(j+1) ≤ N*row+col :=
        le_trans (Nat.mul_le_mul_left N (by omega)) (Nat.le_add_right _ _)
      rw [row_end_eq N target j hj]
      exact Or.inr (by omega)
  have h0 : f.memory (target+2*(N*row+col))=s.memory (target+2*(N*row+col)) :=by
    apply hf
    rcases hOutside with hLow|hHigh
    · exact Or.inl (by omega)
    · exact Or.inr hHigh
  have h1 : f.memory (target+2*(N*row+col)+1)=s.memory (target+2*(N*row+col)+1) :=by
    apply hf
    rcases hOutside with hLow|hHigh
    · exact Or.inl hLow
    · exact Or.inr (by omega)
  simp only [readComplex,h0,h1]

theorem row_frame_prefix (N target j : ℕ) (s f : MachineState)
    (hf : SpanFrame s f (target+2*(N*j+j)) (N-j))
    (col : ℕ) (hc : col < j) :
    readComplex f.memory target (N*j+col)=readComplex s.memory target (N*j+col) :=by
  have h0 : f.memory (target+2*(N*j+col))=s.memory (target+2*(N*j+col)) :=
    hf _ (Or.inl (by omega))
  have h1 : f.memory (target+2*(N*j+col)+1)=s.memory (target+2*(N*j+col)+1) :=
    hf _ (Or.inl (by omega))
  simp only [readComplex,h0,h1]

theorem row_frame_contained (N target j : ℕ) (hj : j < N) (addr : ℕ)
    (hOut : addr < target ∨ target+2*(N*N) ≤ addr) :
    addr < target+2*(N*j+j) ∨ target+2*(N*j+j)+2*(N-j) ≤ addr :=by
  have hEnd : target+2*(N*j+j)+2*(N-j) ≤ target+2*(N*N) :=by
    rw [row_end_eq N target j (by omega)]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))) _
  omega

theorem row_read_written (N target j col : ℕ) (memory : ℕ → ℝ) (hc : j ≤ col) :
    readComplex memory (target+2*(N*j+j)) (col-j)=
      readComplex memory target (N*j+col) :=by
  rw [read_shift]
  have hIndex : N*j+j+(col-j)=N*j+col:=by omega
  rw [hIndex]

end NLARootSeedToeplitzMachine
end
