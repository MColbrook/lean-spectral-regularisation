module

public import SpectralRegularisation.Implementation.RootGeneralAuxiliaryProductArgsWork

@[expose] public section

/-! A charged FFT call reads ten persistent ports, runs the index setup,
and executes the Cauchy kernel. Its output is the matrix product on the
original memory. Addresses above 51000 and live words outside the output
interval survive the complete call. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralAuxiliaryProduct
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
  NLAFFTClientCauchyDenseCanonicalData NLAFFTClientResolventStoredSourceData NLAFFTClientCauchyDenseTailData

def callProgram {q R : ℕ} (p : Ports) (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  sequenceProgram (NLANaturalIndexCode.program (argCode p)) (wholeProgram 32 scheme)

structure Called {q R : ℕ} (p : Ports) (scheme : NLAFixedRankMatrix.Scheme q R)
    (n w cols rhs output base : ℕ) (A : CMatrix n) (s f : MachineState) (ticks : ℕ) : Prop where
  execution : execute (callProgram p scheme) ticks s=some f
  halted : Halted (callProgram p scheme) f
  clock : ticks ≤ 12+wholeClock 32 q R n w cols base
  product : rawMatrix f.memory output n cols=A*rawMatrix s.memory rhs n cols
  memory : ∀ x, x < base → (x < output ∨ output+2*(n*cols) ≤ x) → f.memory x=s.memory x
  indices : ∀ i, 51000 ≤ i → f.indices i=s.indices i
  reals : ∀ i, 32 ≤ i → f.registers i=s.registers i

theorem call_correct {q R n w cols a b u v rhs output base : ℕ} (p : Ports)
    (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q) (s : MachineState) (pc : s.pc=0)
    (ports : Args n w cols a b u v rhs output base (run (argCode p) s))
    (live : NLACauchyDenseDomain.SourcesBefore n w cols a b u v rhs output base)
    (l m : Fin n → ℂ) (hl : vectorWords n s.memory a=l) (hm : vectorWords n s.memory b=m)
    (il : Function.Injective l) (im : Function.Injective m) (sep : ∀ i j, l i≠m j)
    (A : CMatrix n) (disp : diagonal l*A-A*diagonal m=rawMatrix s.memory u n w*rawMatrix s.memory v w n) :
    ∃ ticks f, Called p scheme n w cols rhs output base A s f ticks := by
  let ready:=run (argCode p) s
  let input:={ready with pc:=0}
  have ex:=NLANaturalIndexCode.program_correct (argCode p) s pc
  have mem : input.memory=s.memory := run_memory _ _
  have pr : Args n w cols a b u v rhs output base input :=
    ⟨ports.order,ports.width,ports.columns,ports.left,ports.right,ports.u_ptr,ports.v_ptr,
      ports.rhs_ptr,ports.output_ptr,ports.base_ptr⟩
  obtain ⟨t,f,h⟩:=product_stage scheme hq input rfl pr live l m (mem.symm ▸ hl) (mem.symm ▸ hm)
    il im sep A (mem.symm ▸ disp)
  let ticks:=(argCode p).length+1+t
  let final:=relocateState (NLANaturalIndexCode.program (argCode p)).length f
  have he:=execute_sequence (NLANaturalIndexCode.program (argCode p)) (wholeProgram 32 scheme)
    s ready f (argCode p).length t ex.1 ex.2.1 h.execution
  refine ⟨ticks,final,he,halted_sequence _ _ _ h.halted,?_,?_,?_,?_,?_⟩
  · have ht:=h.clock
    have len : (argCode p).length=11 := rfl
    dsimp only [ticks]
    omega
  · change rawMatrix f.memory output n cols=_
    rw [h.product,mem]
  · intro x hx ho
    exact (h.data.memory x hx ho).trans (congrFun mem x)
  · intro i hi
    exact (h.data.indices i hi).trans (arg_frame p s i (by omega))
  · intro i hi
    exact (h.data.reals i hi).trans (congrFun (run_reals (argCode p) s) i)

end NLARootGeneralAuxiliaryProduct
end
