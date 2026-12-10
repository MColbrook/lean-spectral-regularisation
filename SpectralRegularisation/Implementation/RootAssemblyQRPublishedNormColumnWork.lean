module

public import SpectralRegularisation.Implementation.RootAssemblyQRPackedBracketFrontierWork
public import SpectralRegularisation.Implementation.RootAssemblyQRDividePublishedWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def packedNormalizeAndAppend:Program:=sequenceProgram packedNormBracket divideAppend

/-- The same actual d controls every division and its two-word triangular
diagonal. Both the input residual and all earlier data survive the append. -/
theorem publish_normalized_residual {n:ℕ} (s:MachineState) (b:ℕ) (u:EuclideanSpace ℂ (Fin n))
    (start:s.pc=0) (bits:s.indices 104=b) (dim:s.indices 106=n)
    (source:s.indices 105+2*n≤s.indices 31)
    (hre:∀ i:Fin n,s.memory (s.indices 105+2*i.val)=(u i).re)
    (him:∀ i:Fin n,s.memory (s.indices 105+2*i.val+1)=(u i).im)
    (away:(4/5:ℝ)*((2:ℝ)^b)⁻¹≤‖u‖) (cap:‖u‖≤4):
    ∃ (t:ℕ) (f:MachineState),let d:=f.registers 14; let q:EuclideanSpace ℂ (Fin n):=(d:ℂ)⁻¹ • u
      execute packedNormalizeAndAppend t s=some f ∧ Halted packedNormalizeAndAppend f ∧
      t≤22*n+552*b+312 ∧ 0<d ∧ ‖u‖≤d ∧ d≤(1+(((2:ℝ)^b)⁻¹)^10)*‖u‖ ∧
      f.indices 107=s.indices 31 ∧ f.indices 108=s.indices 31+2*n ∧ f.indices 31=s.indices 31+2*n+2 ∧
      (∀ i:Fin n,f.memory (s.indices 31+2*i.val)=(q i).re ∧ f.memory (s.indices 31+2*i.val+1)=(q i).im) ∧
      f.memory (s.indices 31+2*n)=d ∧ f.memory (s.indices 31+2*n+1)=0 ∧
      (∀ a:ℕ,a<s.indices 31 ∨ f.indices 31≤a → f.memory a=s.memory a) ∧
      (∀ (i : ℕ), 103 ≤ i → i≠107 → i≠108 → f.indices i=s.indices i) ∧
      (∀ (i : ℕ), 18 ≤ i → f.registers i=s.registers i):=by
  obtain ⟨v,a,bracket,stop,price,pos,lower,upperBound,mem,idx,regs⟩:=
    packed_norm_bracket s b u start bits dim hre him away cap
  have F:=packed_bracket_frontier bracket
  have src:=idx 105 (by decide)
  have N: a.indices 106=n:=(idx 106 (by decide)).trans dim
  have sp: a.indices 105+2*a.indices 106≤a.indices 31:=by rw [src,N,F];exact source
  obtain ⟨f,division,halt,qbase,diagonal,frontier,d,words,diagRe,diagIm,unchanged,fi,fr⟩:=
    divided_column_words {a with pc:=0} rfl sp pos.ne'
  change f.registers 14=a.registers 14 at d
  change f.indices 107=a.indices 31 at qbase
  change f.indices 108=a.indices 31+2*a.indices 106 at diagonal
  change f.indices 31=a.indices 31+2*a.indices 106+2 at frontier
  change ∀ i:ℕ,i<2*a.indices 106 → f.memory (a.indices 31+i)=a.memory (a.indices 105+i)/a.registers 14 at words
  change f.memory (a.indices 31+2*a.indices 106)=a.registers 14 at diagRe
  change f.memory (a.indices 31+2*a.indices 106+1)=0 at diagIm
  change ∀ x:ℕ,x<a.indices 31 ∨ f.indices 31≤x → f.memory x=a.memory x at unchanged
  rw [F,N] at diagonal frontier diagRe diagIm
  rw [F,N,src,mem] at words
  rw [F,mem] at unchanged
  refine ⟨_,_,execute_sequence packedNormBracket divideAppend s a f v (12*a.indices 106+13) bracket stop division,
    halted_sequence _ _ _ halt,by omega,d ▸ pos,d ▸ lower,d ▸ upperBound,qbase.trans F,diagonal,frontier,?_,
    diagRe.trans d.symm,diagIm,unchanged,?_,?_⟩
  · intro i
    have i₀:=words (2*i.val) (by have h:=i.isLt;omega)
    have i₁:=words (2*i.val+1) (by have h:=i.isLt;omega)
    rw [hre i] at i₀
    rw [←Nat.add_assoc,←Nat.add_assoc,him i] at i₁
    constructor
    · change f.memory _=(((f.registers 14:ℂ)⁻¹)*(u i)).re
      rw [d,←Complex.ofReal_inv]
      simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,div_eq_mul_inv,mul_comm] using i₀
    · change f.memory _=(((f.registers 14:ℂ)⁻¹)*(u i)).im
      rw [d,←Complex.ofReal_inv]
      simpa only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,zero_add,add_zero,div_eq_mul_inv,mul_comm] using i₁
  · intro i hi noQ noD
    exact (fi i (by omega) (Or.inr ⟨by omega,noQ,noD⟩)).trans (idx i hi)
  · intro i hi
    exact (fr i (by omega)).trans (regs i hi)
end NLARootMixedQR
end
