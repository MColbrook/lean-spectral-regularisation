module


public import SpectralRegularisation.Implementation.RootAssemblyPaddedArrayDivisorWork
public import SpectralRegularisation.Implementation.ComplexQuotientArrayWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyBasisWrite
open DeterministicSpectralRegularisation NLAPolynomialDegree NLARootAssemblyPaddedBasis

/-- The flat complex stream and the usual row-major matrix describe
the same physical words. -/
def squareWords (memory:ℕ→ℝ) (base n:ℕ) (i j:Fin n) : ℂ :=
  readComplex memory base (i.val*n+j.val)

/-- Apply the existing quotient array program directly to the whole
numerator and the diagonally corrected differences. Every one of its
real divisions is licensed by the input spectrum's injectivity. -/
theorem square_array_division (n a b output:ℕ) (hn:0<n) (s:MachineState)
    (eigen : Fin n→ℂ) (separated:Function.Injective eigen)
    (hB:squareWords s.memory b n=squareDivisor eigen)
    (sepA:a+2*(n*n)≤output ∨ output+2*(n*n)≤a)
    (sepB:b+2*(n*n)≤output ∨ output+2*(n*n)≤b)
    (count:s.indices 0=n*n) (num:s.indices 15=a) (den:s.indices 16=b) (dest:s.indices 17=output) :
    ∃ t f,execute NLAComplexQuotientArrayProgram.arrayProgram t {s with pc:=0}=some f ∧
      Halted NLAComplexQuotientArrayProgram.arrayProgram f ∧ t≤31*(n*n)+9 ∧
      (∀ i j,squareWords f.memory output n i j=squareWords s.memory a n i j/squareDivisor eigen i j) ∧
      (∀ q,q<output ∨ output+2*(n*n)≤q → f.memory q=s.memory q) ∧
      (∀ r,2750≤r → f.indices r=s.indices r) ∧ (∀ r,8≤r → f.registers r=s.registers r) := by
  have valid (x:ℕ) (hx:x<n*n) : readComplex s.memory b x≠0:=by
    let i:Fin n:=⟨x/n,(Nat.div_lt_iff_lt_mul hn).2 hx⟩
    let j:Fin n:=⟨x%n,Nat.mod_lt _ hn⟩
    have address:i.val*n+j.val=x:=by
      change x/n*n+x%n=x
      rw [Nat.mul_comm (x/n) n,Nat.div_add_mod]
    have eq:=congrFun (congrFun hB i) j
    rw [squareWords,address] at eq
    rw [eq]
    exact square_divisor_ne_zero separated i j
  obtain ⟨t,f,ex,hf,time,_,_,words,frame,idx,reg⟩:=
    NLAComplexQuotientArray.arrayProgram_correct (n*n) a b output _ _ sepA sepB valid {s with pc:=0}
      rfl count num den dest (fun _ _=>rfl) (fun _ _=>rfl)
  refine ⟨_,_,ex,hf,time,?_,frame,idx,reg⟩
  intro i j
  have rowBound:=Nat.mul_le_mul_right n (show i.val+1≤n from i.isLt)
  rw [Nat.add_mul,one_mul] at rowBound
  have column:=j.isLt
  have entry:=words (i.val*n+j.val) (by omega)
  change squareWords f.memory output n i j=squareWords s.memory a n i j/squareWords s.memory b n i j at entry
  simpa only [hB] using entry

end NLARootAssemblyBasisWrite
end
