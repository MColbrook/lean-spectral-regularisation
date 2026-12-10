module

public import SpectralRegularisation.Implementation.RootSeedMatrixMixWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedHessenbergPair
open DeterministicSpectralRegularisation

def SpanFrame (s f : MachineState) (base n : ℕ) : Prop :=
  ∀address, (address < base ∨ base+2*(n*n)≤address) → f.memory address=s.memory address

theorem SpanFrame.trans {s u f : MachineState} {base n : ℕ}
    (h : SpanFrame s u base n) (g : SpanFrame u f base n) : SpanFrame s f base n :=
  fun address ha => (g address ha).trans (h address ha)

theorem matrix_word_bound (n row col part : ℕ) (hr : row < n) (hc : col < n) (hp : part < 2) :
    2*(n*row+col)+part < 2*(n*n) := by
  have h : n*row+n≤n*n := by
    simpa [Nat.mul_succ,Nat.succ_mul,Nat.mul_comm] using Nat.mul_le_mul_left n (Nat.succ_le_iff.mpr hr)
  omega

theorem matrixWords_of_span_frame {s f : MachineState} (base other n : ℕ)
    (h : SpanFrame s f base n)
    (sep : other+2*(n*n)≤base ∨ base+2*(n*n)≤other) :
    matrixWords f.memory other n=matrixWords s.memory other n := by
  ext row col
  have heq : ∀u, u < 2 →
      f.memory (other+2*(n*row.val+col.val)+u)=s.memory (other+2*(n*row.val+col.val)+u) := by
    intro u hu
    have hb:=matrix_word_bound n row.val col.val u row.isLt col.isLt hu
    apply h
    rcases sep with hsep|hsep
    · left
      omega
    · right
      omega
  apply Complex.ext
  · simpa [matrixWords,NLARootComplexPairMix.cell] using heq 0 (by decide)
  · simpa [matrixWords,NLARootComplexPairMix.cell] using heq 1 (by decide)

theorem row_mix_span {s f : MachineState} (base n : ℕ) (p q : Fin n)
    (hCount : s.indices 0=n) (hA : s.indices 15=base+2*(n*p.val))
    (hB : s.indices 16=base+2*(n*q.val)) (hStride : s.indices 17=2)
    (hout : NLARootComplexPairMix.Output s f) : SpanFrame s f base n := by
  intro address hOutside
  apply hout.outside
  · intro i hi part hp heq
    have hi' : i < n := by simpa only [hCount] using hi
    have hb:=matrix_word_bound n p.val i part p.isLt hi' hp
    have ha : address=base+(2*(n*p.val+i)+part) := by
      rw [heq,hA,hStride]
      ring
    rcases hOutside with hlt|hle <;> omega
  · intro i hi part hp heq
    have hi' : i < n := by simpa only [hCount] using hi
    have hb:=matrix_word_bound n q.val i part q.isLt hi' hp
    have ha : address=base+(2*(n*q.val+i)+part) := by
      rw [heq,hB,hStride]
      ring
    rcases hOutside with hlt|hle <;> omega

theorem column_mix_span {s f : MachineState} (base n : ℕ) (p q : Fin n)
    (hCount : s.indices 0=n) (hA : s.indices 15=base+2*p.val)
    (hB : s.indices 16=base+2*q.val) (hStride : s.indices 17=2*n)
    (hout : NLARootComplexPairMix.Output s f) : SpanFrame s f base n := by
  intro address hOutside
  apply hout.outside
  · intro i hi part hp heq
    have hi' : i < n := by simpa only [hCount] using hi
    have hb:=matrix_word_bound n i p.val part hi' p.isLt hp
    have ha : address=base+(2*(n*i+p.val)+part) := by
      rw [heq,hA,hStride]
      ring
    rcases hOutside with hlt|hle <;> omega
  · intro i hi part hp heq
    have hi' : i < n := by simpa only [hCount] using hi
    have hb:=matrix_word_bound n i q.val part hi' q.isLt hp
    have ha : address=base+(2*(n*i+q.val)+part) := by
      rw [heq,hB,hStride]
      ring
    rcases hOutside with hlt|hle <;> omega

end NLARootSeedHessenbergPair
end
