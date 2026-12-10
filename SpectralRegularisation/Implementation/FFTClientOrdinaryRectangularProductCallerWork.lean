module

/- Attributed higher-client port of OrdinaryRectangularProductCallerWork; original guarded
source SHA256 03fa7a09214b1d204f5a48087fc8190e25c776a9d162257d69627b0bc8c6928e. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.FFTClientOrdinaryRectangularProductRootWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientOrdinaryRectangularProductCaller
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientOrdinaryRectangularProductProgram NLAOrdinaryRectangularProductWords
open NLAFFTClientOrdinaryRectangularProductRoot

theorem matrixProgram_in_caller (before after : Program) (stop : Instruction)
    (n k K L B : ℕ) (s : MachineState) (hp : s.pc=before.length)
    (hk : s.indices 47000=k) (hn : s.indices 47001=n)
    (hK : s.indices 47002=K) (hL : s.indices 47003=L) (hB : s.indices 47004=B)
    (hKs : K+2*k*k≤B) (hLs : L+2*k*n≤B) :
    ∃final, execute (embedProgram before matrixProgram after stop) (clock n k) s=some final ∧
      (embedProgram before matrixProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+NLAFFTClientOrdinaryRectangularProductProgram.address 9 ∧
      final.indices 0=k ∧ final.indices 1=n ∧ final.indices 15=B ∧
      final.indices 16=B+2*k*n ∧ final.indices 17=B+2*k*n ∧
      (∀row, row < k → ∀col, col < n →
        readComplex final.memory B (row*n+col)=entryValue s.memory n k K L row col) ∧
      (∀x, x < B ∨ B+2*k*n≤x → final.memory x=s.memory x) ∧
      (∀r,47200≤r → final.indices r=s.indices r) ∧
      (∀r,8≤r → final.registers r=s.registers r) := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨final,he,hh,hpc,h0,h1,h15,h16,h17,hw,hm,hi,hr⟩:=
    matrixProgram_correct n k K L B initial rfl hk hn hK hL hB hKs hLs
  have hs : relocateState before.length initial=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hp]
  have ht:=embedProgram_execute before matrixProgram after stop (clock n k) initial final he
  rw [hs] at ht
  exact ⟨relocateState before.length final,ht,
    embedProgram_halt_target before matrixProgram after stop final hh,
    congrArg (before.length+·) hpc,h0,h1,h15,h16,h17,hw,hm,hi,hr⟩

theorem clock_real_bound (n k : ℕ) :
    (clock n k:ℝ)≤50*((n:ℝ)+1)*((k:ℝ)+1)^2 := by
  exact_mod_cast clock_schoolbook n k

end NLAFFTClientOrdinaryRectangularProductCaller
