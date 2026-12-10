module

public import SpectralRegularisation.Implementation.ComplexProductArrayWork
public import SpectralRegularisation.Implementation.ComplexQuotientArrayWork
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQWordSubtractWork

@[expose] public section

/-! Attributed reuse of the actual ordinary product, guarded quotient and
word-subtraction loops. This interface is used by the rational value/jet
consumer; it receives actual input-word equalities, never a supplied
execution, output array or clock certificate. Unchanged kernels and their
proofs receive zero repeated proof credit. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationComplexBinaryKernel
open DeterministicSpectralRegularisation NLAPolynomialDegree

inductive Operation where
  | product | quotient | difference
  deriving DecidableEq

def kernel : Operation → Program
  | .product => NLAComplexProductArrayProgram.arrayProgram
  | .quotient => NLAComplexQuotientArrayProgram.arrayProgram
  | .difference => NLARealWordSubtract.subtractProgram

def inputCount : Operation → ℕ → ℕ
  | .product,N | .quotient,N => N
  | .difference,N => 2*N

def value : Operation → ℂ → ℂ → ℂ
  | .product,x,y => x*y
  | .quotient,x,y => x/y
  | .difference,x,y => x-y

def admissible : Operation → ℕ → (ℕ → ℂ) → Prop
  | .product,_,_ | .difference,_,_ => True
  | .quotient,N,y => ∀ i<N,y i≠0

def clock : Operation → ℕ → ℕ
  | .product,N => 26*N+9
  | .quotient,N => 31*N+9
  | .difference,N => 18*N+7

theorem kernel_correct (op : Operation) (N a b output : ℕ) (x y : ℕ → ℂ)
    (hSeparateA : a+2*N ≤ output ∨ output+2*N ≤ a)
    (hSeparateB : b+2*N ≤ output ∨ output+2*N ≤ b)
    (hAdmissible : admissible op N y) (initial : MachineState) (hpc : initial.pc=0)
    (hN : initial.indices 0=inputCount op N) (hA : initial.indices 15=a)
    (hB : initial.indices 16=b) (hOutput : initial.indices 17=output)
    (hX : ∀ i<N,readComplex initial.memory a i=x i)
    (hY : ∀ i<N,readComplex initial.memory b i=y i) :
    ∃ ticks final,execute (kernel op) ticks initial=some final ∧ Halted (kernel op) final ∧
      ticks ≤ clock op N ∧
      (∀ i<N,readComplex final.memory output i=value op (x i) (y i)) ∧
      (∀ z,z<output ∨ output+2*N ≤ z → final.memory z=initial.memory z) ∧
      (∀ i,42010 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,8 ≤ i → final.registers i=initial.registers i) := by
  cases op with
  | product =>
    obtain ⟨ticks,final,he,hh,ht,hpf,hcount,hw,hm,hi,hr⟩:=
      NLAComplexProductArray.arrayProgram_correct N a b output x y hSeparateA hSeparateB
        initial hpc hN hA hB hOutput hX hY
    exact ⟨ticks,final,he,hh,ht,hw,hm,hi,hr⟩
  | quotient =>
    obtain ⟨ticks,final,he,hh,ht,hpf,hcount,hw,hm,hi,hr⟩:=
      NLAComplexQuotientArray.arrayProgram_correct N a b output x y hSeparateA hSeparateB
        hAdmissible initial hpc hN hA hB hOutput hX hY
    exact ⟨ticks,final,he,hh,ht,hw,hm,fun i h=>hi i (by omega),hr⟩
  | difference =>
    obtain ⟨ticks,final,he,hh,ht,hw,hm,hcount,hi,hr⟩:=
      NLAFFTClientBatchedGeneralQWordSubtract.subtract_complex_correct N a b output initial
        hpc hN hA hB hOutput hSeparateA.symm hSeparateB.symm
    refine ⟨ticks,final,he,hh,ht,?_,hm,fun i h=>hi i (by omega),fun i h=>hr i (by omega)⟩
    intro i hi
    rw [hw i hi,hX i hi,hY i hi]
    rfl

end NLALocalIterationComplexBinaryKernel
end
