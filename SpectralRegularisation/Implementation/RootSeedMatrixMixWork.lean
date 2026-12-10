module

public import SpectralRegularisation.Implementation.RootComplexPairMixExecutionWork
public import SpectralRegularisation.Implementation.RootSeedPairCoefficientsProgramWork
public import SpectralRegularisation.Implementation.RootSeedRowColumnMixWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedHessenbergPair
open DeterministicSpectralRegularisation
open NLARootComplexPairMix NLARootSeedPairCoefficients NLARootSeedRowColumnMix

def matrixWords (mem : ℕ → ℝ) (base n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => cell mem base 2 (n*i.val+j.val)

theorem mixed_rows {s f : MachineState} (base n : ℕ) (p q : Fin n) (hpq : p ≠ q)
    (hCount : s.indices 0=n) (hA : s.indices 15=base+2*(n*p.val))
    (hB : s.indices 16=base+2*(n*q.val)) (hStride : s.indices 17=2)
    (hout : NLARootComplexPairMix.Output s f) :
    matrixWords f.memory base n=
      mixRows p q (coefficients s.registers 60) (matrixWords s.memory base n) := by
  ext row col
  by_cases hrow : row=p
  · subst row
    have hv:=hout.first_words col.val (by rw [hCount];exact col.isLt)
    rw [hA,hB,hStride] at hv
    simpa [matrixWords,cell,mixFirst,coefficients,mixRows,Nat.mul_add,Nat.add_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hv
  · by_cases hrowq : row=q
    · subst row
      have hv:=hout.second_words col.val (by rw [hCount];exact col.isLt)
      rw [hA,hB,hStride] at hv
      simpa [matrixWords,cell,mixSecond,coefficients,mixRows,Ne.symm hpq,Nat.mul_add,Nat.add_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hv
    · have hrp : row.val ≠ p.val:=fun heq => hrow (Fin.ext heq)
      have hrq : row.val ≠ q.val:=fun heq => hrowq (Fin.ext heq)
      have hAway : ∀u, u < 2 →
          f.memory (base+2*(n*row.val+col.val)+u)=s.memory (base+2*(n*row.val+col.val)+u) := by
        intro u hu
        apply hout.outside
        · intro i hi v hv
          rw [hA,hStride]
          have hi' : i < n := by simpa only [hCount] using hi
          convert NLAVectorAddressSeparation.row_words_ne base n row.val p.val col.val i u v hrp col.isLt hi' hu hv using 1 <;> ring
        · intro i hi v hv
          rw [hB,hStride]
          have hi' : i < n := by simpa only [hCount] using hi
          convert NLAVectorAddressSeparation.row_words_ne base n row.val q.val col.val i u v hrq col.isLt hi' hu hv using 1 <;> ring
      simp only [mixRows,if_neg hrow,if_neg hrowq]
      apply Complex.ext
      · simpa [matrixWords,cell] using hAway 0 (by decide)
      · simpa [matrixWords,cell] using hAway 1 (by decide)

theorem mixed_columns {s f : MachineState} (base n : ℕ) (p q : Fin n) (hpq : p ≠ q)
    (hCount : s.indices 0=n) (hA : s.indices 15=base+2*p.val)
    (hB : s.indices 16=base+2*q.val) (hStride : s.indices 17=2*n)
    (hout : NLARootComplexPairMix.Output s f) :
    matrixWords f.memory base n=
      mixColumns p q (coefficients s.registers 60).transpose (matrixWords s.memory base n) := by
  ext row col
  by_cases hcol : col=p
  · subst col
    have hv:=hout.first_words row.val (by rw [hCount];exact row.isLt)
    rw [hA,hB,hStride] at hv
    simpa [matrixWords,cell,mixFirst,coefficients,mixColumns,Matrix.transpose_apply,
      Nat.mul_add,Nat.add_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hv
  · by_cases hcolq : col=q
    · subst col
      have hv:=hout.second_words row.val (by rw [hCount];exact row.isLt)
      rw [hA,hB,hStride] at hv
      simpa [matrixWords,cell,mixSecond,coefficients,mixColumns,Matrix.transpose_apply,Ne.symm hpq,
        Nat.mul_add,Nat.add_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hv
    · have hcp : col.val ≠ p.val:=fun heq => hcol (Fin.ext heq)
      have hcq : col.val ≠ q.val:=fun heq => hcolq (Fin.ext heq)
      have hAway : ∀u, u < 2 →
          f.memory (base+2*(n*row.val+col.val)+u)=s.memory (base+2*(n*row.val+col.val)+u) := by
        intro u hu
        apply hout.outside
        · intro i hi v hv
          rw [hA,hStride]
          convert NLAVectorAddressSeparation.column_words_ne base n col.val p.val row.val i u v col.isLt p.isLt hcp hu hv using 1 <;> ring
        · intro i hi v hv
          rw [hB,hStride]
          convert NLAVectorAddressSeparation.column_words_ne base n col.val q.val row.val i u v col.isLt q.isLt hcq hu hv using 1 <;> ring
      simp only [mixColumns,if_neg hcol,if_neg hcolq]
      apply Complex.ext
      · simpa [matrixWords,cell] using hAway 0 (by decide)
      · simpa [matrixWords,cell] using hAway 1 (by decide)

end NLARootSeedHessenbergPair
end
