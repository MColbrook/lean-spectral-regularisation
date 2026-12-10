module

public import SpectralRegularisation.Implementation.RootAssemblyMomentGramMantissaArrayWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentGramMantissaWindowWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentCompactGramWordsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace NLARootBatch.MomentConstruction
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.Packed
structure IntegerGramBank (n d p:ℕ) (R:ℕ→ℕ→ℂ) (ptr:ℕ) (f:MachineState):Prop where
  span:ptr+2*((n-d)*(n-d))≤f.indices 31
  entries:∀ i j:Fin (n-d),∃ (realDigit imagDigit:ℤ),
    let b:=momentPackingBits n p
    let h:=groupMesh b
    let z:ℂ:=⟨(realDigit:ℝ),(imagDigit:ℝ)⟩
    NLAPolynomialDegree.readComplex f.memory ptr (j.val*(n-d)+i.val)=z ∧
      |(realDigit:ℝ)*h|≤1 ∧ |(imagDigit:ℝ)*h|≤1 ∧
      -(groupMantissa b:ℤ) ≤ realDigit ∧ realDigit≤(groupMantissa b:ℤ) ∧
      -(groupMantissa b:ℤ) ≤ imagDigit ∧ imagDigit≤(groupMantissa b:ℤ) ∧
      ‖(32*(h:ℂ))*z-((tailMatrix d n R)ᴴ*tailMatrix d n R) i j‖≤2*((2:ℝ)^p)⁻¹

theorem measured_integer_bank (side:Bool)(s:MachineState)(pc:s.pc=0)(n d p:ℕ)(R:ℕ→ℕ→ℂ)
    (dim:s.indices 180000=n) (cut:s.indices 185150=d) (n1:1≤n)
    (measured:MeasuredTailGram n d p R (s.indices (gramResultPort side)) s)
    (trueBound:∀ i j:Fin (n-d),‖((tailMatrix d n R)ᴴ*tailMatrix d n R) i j‖≤16):
    let b:=momentPackingBits n p
    s.indices 132702=26*b → s.registers 132730=groupMesh b → s.registers 132731=(groupMantissa b:ℝ) →
    s.registers 132732=((2^(26*b):ℕ):ℝ) →
    ∃ t f,execute (quantizeGramSide side) t s=some f ∧ Halted (quantizeGramSide side) f ∧
      t≤2*((n-d)*(n-d))*(7*(26*b)+26)+19 ∧ f.indices (mantissaPort side)=s.indices 31 ∧
      f.indices 31=s.indices 31+2*((n-d)*(n-d)) ∧ IntegerGramBank n d p R (f.indices (mantissaPort side)) f ∧
      (∀ x,x<s.indices 31 → f.memory x=s.memory x) ∧
      (∀ i, 178000 ≤ i → i≠mantissaPort side → i∉[187467,187468,187469] → f.indices i=s.indices i) ∧
      (∀ i, 178000 ≤ i → i≠187469 → f.registers i=s.registers i) ∧
      f.indices 132702=s.indices 132702 ∧ f.registers 132730=s.registers 132730 ∧
      f.registers 132731=s.registers 132731 ∧ f.registers 132732=s.registers 132732:=by
  intro b bits mesh shift radix
  obtain ⟨live,small,acc⟩:=measured_restricted_gram_words measured trueBound
  obtain ⟨t,f,go,hf,time,ptr,top,words,rest⟩:=quantize_gram_side side s pc n d b dim cut n1 (moment_packing_budget n p)
    bits mesh shift radix live small
  refine ⟨t,f,go,hf,time,ptr,top,⟨?_,?_⟩,rest⟩
  · rw [ptr,top]
  · intro i j
    let k:=j.val*(n-d)+i.val
    let sourceBase:=s.indices (gramResultPort side)
    let x:=NLAPolynomialDegree.readComplex s.memory sourceBase k
    have cap:2*k+1<2*((n-d)*(n-d)):=by have up:=Nat.mul_le_mul_right (n-d) j.isLt;rw [Nat.succ_mul] at up;have hi:=i.isLt;dsimp [k];omega
    have xr:x.re=s.memory (sourceBase+2*k):=rfl
    have xi:x.im=s.memory (sourceBase+(2*k+1)):=by change s.memory (sourceBase+2*k+1)=_;rw [Nat.add_assoc]
    have rw0:=words (2*k) (by omega)
    have rw1:=words (2*k+1) cap
    have rSmall:|x.re|≤17:=xr ▸ small (2*k) (by omega)
    have iSmall:|x.im|≤17:=xi ▸ small (2*k+1) cap
    have re:=gram_mantissa_window (n:=n) (p:=p) rSmall
    have im:=gram_mantissa_window (n:=n) (p:=p) iSmall
    refine ⟨meshInt (x.re/32) (groupMesh b),meshInt (x.im/32) (groupMesh b),?_,re.1,im.1,re.2.1,re.2.2,im.2.1,im.2.2,?_⟩
    · apply Complex.ext
      · change f.memory (f.indices (mantissaPort side)+2*k)=_;rw [rw0,xr]
      · change f.memory (f.indices (mantissaPort side)+2*k+1)=_;rw [Nat.add_assoc,rw1,xi]
    · exact dequantized_gram_error (n:=n) (p:=p) (acc i j)
end NLARootBatch.MomentConstruction
end
