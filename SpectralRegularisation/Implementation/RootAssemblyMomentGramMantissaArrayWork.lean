module

public import SpectralRegularisation.Implementation.RootAssemblyMomentGramMantissaHeaderWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentGramMantissaErrorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace NLARootBatch.MomentConstruction
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.Packed
def quantizeGramSide (side:Bool):=sequenceProgram (gramIntegerHeader side) QuantArray.arrayCode

theorem quantize_gram_side (side:Bool)(s:MachineState)(pc:s.pc=0)(n d b:ℕ)
    (dim:s.indices 180000=n) (cut:s.indices 185150=d) (n1:1≤n) (budget:(2*n)^4≤2^b)
    (bits:s.indices 132702=26*b) (mesh:s.registers 132730=groupMesh b)
    (shift:s.registers 132731=(groupMantissa b:ℝ)) (radix:s.registers 132732=((2^(26*b):ℕ):ℝ))
    (span:s.indices (gramResultPort side)+2*((n-d)*(n-d))≤s.indices 31)
    (small:∀ i<2*((n-d)*(n-d)),|s.memory (s.indices (gramResultPort side)+i)|≤17):
    let q:=n-d
    ∃ t f,execute (quantizeGramSide side) t s=some f ∧ Halted (quantizeGramSide side) f ∧
      t≤2*(q*q)*(7*(26*b)+26)+19 ∧ f.indices (mantissaPort side)=s.indices 31 ∧
      f.indices 31=s.indices 31+2*(q*q) ∧
      (∀ i<2*(q*q),f.memory (f.indices (mantissaPort side)+i)=
        (meshInt (s.memory (s.indices (gramResultPort side)+i)/32) (groupMesh b):ℝ)) ∧
      (∀ x,x<s.indices 31 → f.memory x=s.memory x) ∧
      (∀ i, 178000 ≤ i → i≠mantissaPort side → i∉[187467,187468,187469] → f.indices i=s.indices i) ∧
      (∀ i, 178000 ≤ i → i≠187469 → f.registers i=s.registers i) ∧
      f.indices 132702=s.indices 132702 ∧ f.registers 132730=s.registers 132730 ∧
      f.registers 132731=s.registers 132731 ∧ f.registers 132732=s.registers 132732:=by
  intro q
  change s.indices (gramResultPort side)+2*(q*q)≤s.indices 31 at span
  obtain ⟨a,header,ha,total,ptr,stride,out,zero,nb,saved,ending,M,H,R,mem,ni,rr⟩:=gram_integer_header side s pc
  let c:MachineState:={a with pc:=0}
  rw [dim,cut] at total
  change a.indices 131070=2*(q*q) at total
  have S:0<groupMesh b:=by unfold groupMesh groupScale;positivity
  obtain ⟨_,wide,_,_,cap⟩:=dyadic_target_choices n b n1 budget
  change (1:ℝ)≤(groupMantissa b:ℝ)*groupMesh b at cap
  have word(i:ℕ):QuantArray.atWord c i=s.memory (s.indices (gramResultPort side)+i):=by
    change a.memory (a.indices 131071+i*a.indices 131072)=_;rw [ptr,stride,Nat.mul_one,mem]
  have m:c.registers 131027=32*groupMesh b:=M.trans (congrArg (32*·) mesh)
  have r:c.registers 131029=(2:ℝ)^(26*b):=by rw [show c.registers 131029=s.registers 132732 from R,radix];norm_cast
  obtain ⟨v,g,quant,hg,cost,tab,old,ix,rs⟩:=QuantArray.quant_array c rfl (26*b) (groupMantissa b) (32*groupMesh b)
    zero (nb.trans bits) m (H.trans shift) r (by positivity) wide
    (by intro i hi;change i<a.indices 131070 at hi;rw [total] at hi;change a.indices 131071+i*a.indices 131072<a.indices 131073;rw [ptr,stride,out,Nat.mul_one];omega)
    (by intro i hi;change i<a.indices 131070 at hi;rw [total] at hi;rw [word];have sm:=abs_le.mp (small i hi);constructor <;>nlinarith only [sm.1,sm.2,cap])
  have port:g.indices (mantissaPort side)=s.indices 31:=(ix _ (by cases side <;>decide) (by cases side <;>decide) (by cases side <;>decide)).trans saved
  have ft:g.indices 31=s.indices 31+2*(q*q):=by
    rw [ix _ (by decide) (by decide) (by decide)];change a.indices 31=_;rw [ending,total]
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ header ha quant,halted_sequence _ _ _ hg,?_,port,ft,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change v≤a.indices 131070*(7*(26*b)+26)+1 at cost;rw [total] at cost;change 17+1+v≤_;omega
  · intro i hi;have val:=tab i (show i<c.indices 131070 from total ▸ hi)
    change g.memory (g.indices (mantissaPort side)+i)=_
    rw [port];change g.memory (a.indices 131073+i)=_ at val;rw [out,word] at val
    rw [val,(gram_mantissa_scalar _ S).1]
  · intro x hx;exact (old x (Or.inl (show x<c.indices 131073 from out ▸ hx))).trans (congrFun mem x)
  · intro i big ne except
    apply (ix _ (by omega) (by omega) (by omega)).trans
    apply ni;simp [gramIntegerArgs,destination] at except ⊢;omega
  · intro i big except
    exact (rs _ (by omega) (by omega) (by omega)).trans (rr _ (by simp;omega))
  · exact (ix _ (by decide) (by decide) (by decide)).trans (ni _ (by cases side <;>decide))
  all_goals exact (rs _ (by decide) (by decide) (by decide)).trans (rr _ (by decide))
end NLARootBatch.MomentConstruction
end
