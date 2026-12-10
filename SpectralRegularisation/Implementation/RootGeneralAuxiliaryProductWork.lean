module

public import SpectralRegularisation.Implementation.FFTClientCauchyDenseExecutionWork
public import SpectralRegularisation.Implementation.RootGeneralCandidateCoordinatesWork
public import SpectralRegularisation.Implementation.RootGeneralCandidateViewsWork
public import SpectralRegularisation.Implementation.RootInitialCandidateInputsWork

@[expose] public section

/-! Exact FFT Cauchy products for the auxiliary changes and the candidate
coordinate matrix. Matrix values are the entries physically stored in memory.
The whole FFT program supplies its own denominators, arithmetic and clock. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralAuxiliaryProduct
open Matrix DeterministicSpectralRegularisation NLAStructuredCorrection
  NLAFFTClientCauchyDenseCanonicalData NLAFFTClientResolventStoredSourceData
  NLAFFTClientCauchyDenseTailData NLARootGeneralCandidate

structure Args (n w cols a b u v rhs output base : ℕ) (t : MachineState) : Prop where
  order : t.indices 0=n
  width : t.indices 1=w
  columns : t.indices 2=cols
  left : t.indices 15=a
  right : t.indices 16=b
  u_ptr : t.indices 17=u
  v_ptr : t.indices 18=v
  rhs_ptr : t.indices 19=rhs
  output_ptr : t.indices 20=output
  base_ptr : t.indices 21=base

structure ProductResult {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (n w cols a b u v rhs output base : ℕ) (A : CMatrix n)
    (t f : MachineState) (ticks : ℕ) : Prop where
  execution : execute (wholeProgram 32 scheme) ticks t=some f
  halted : Halted (wholeProgram 32 scheme) f
  clock : ticks ≤ wholeClock 32 q R n w cols base
  data : Post n w cols a b u v rhs output base t f
  product : rawMatrix f.memory output n cols=A*rawMatrix t.memory rhs n cols

theorem product_stage {q R n w cols a b u v rhs output base : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (hq : 2 ≤ q) (t : MachineState) (pc : t.pc=0) (args : Args n w cols a b u v rhs output base t)
    (live : NLACauchyDenseDomain.SourcesBefore n w cols a b u v rhs output base)
    (l m : Fin n → ℂ) (hl : vectorWords n t.memory a=l) (hm : vectorWords n t.memory b=m)
    (injL : Function.Injective l) (injM : Function.Injective m) (apart : ∀ i j,l i≠m j)
    (A : CMatrix n) (disp : diagonal l*A-A*diagonal m=rawMatrix t.memory u n w*rawMatrix t.memory v w n) :
    ∃ ticks f,ProductResult scheme n w cols a b u v rhs output base A t f ticks := by
  have il : Function.Injective (vectorWords n t.memory a) := hl.symm ▸ injL
  have im : Function.Injective (vectorWords n t.memory b) := hm.symm ▸ injM
  have sep : ∀ i j : Fin n,NLAPolynomialDegree.readComplex t.memory a i.val ≠ NLAPolynomialDegree.readComplex t.memory b j.val := by
    change ∀ i j,vectorWords n t.memory a i≠vectorWords n t.memory b j
    rwa [hl,hm]
  have dw : diagonal (vectorWords n t.memory a)*A-A*diagonal (vectorWords n t.memory b)=rawMatrix t.memory u n w*rawMatrix t.memory v w n := by
    simpa only [hl,hm] using disp
  obtain ⟨ticks,f,he,hh,ht,p,hw⟩:=NLAFFTClientCauchyDenseExecution.wholeProgram_product
    32 scheme (by decide) hq n w cols a b u v rhs output base t pc
    args.order args.width args.columns args.left args.right args.u_ptr args.v_ptr args.rhs_ptr
    args.output_ptr args.base_ptr live
    (NLARootInitialCandidateInputs.injOn_range_of_fin_injective _ il)
    (NLARootInitialCandidateInputs.injOn_range_of_fin_injective _ im) sep A dw
  exact ⟨ticks,f,he,hh,ht,p,Matrix.ext hw⟩

theorem cauchy_stage {q R n cols a b ones rhs output base : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (hq : 2 ≤ q) (t : MachineState) (pc : t.pc=0) (args : Args n 1 cols a b ones ones rhs output base t)
    (live : NLACauchyDenseDomain.SourcesBefore n 1 cols a b ones ones rhs output base)
    (l m : Fin n → ℂ) (hl : vectorWords n t.memory a=l) (hm : vectorWords n t.memory b=m)
    (injL : Function.Injective l) (injM : Function.Injective m) (apart : ∀ i j,l i≠m j)
    (oc : rawMatrix t.memory ones n 1=onesColumn n) (orow : rawMatrix t.memory ones 1 n=onesRow n) :
    ∃ ticks f,ProductResult scheme n 1 cols a b ones ones rhs output base (cauchyArray l m) t f ticks := by
  apply product_stage scheme hq t pc args live l m hl hm injL injM apart
  rw [oc,orow]
  exact cauchyArray_displacement l m apart

theorem coordinates_stage {q R n r cols a b negQ gen rhs output base : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (hq : 2 ≤ q) (t : MachineState) (pc : t.pc=0) (args : Args n r cols a b negQ gen rhs output base t)
    (live : NLACauchyDenseDomain.SourcesBefore n r cols a b negQ gen rhs output base)
    (lambda z : Fin n → ℂ) (hl : vectorWords n t.memory a=lambda) (hm : vectorWords n t.memory b=z)
    (injL : Function.Injective lambda) (injZ : Function.Injective z) (apart : ∀ i j,z j≠lambda i)
    (Q : Matrix (Fin n) (Fin r) ℂ) (qn : rawMatrix t.memory negQ n r= -Q) :
    ∃ ticks f,ProductResult scheme n r cols a b negQ gen rhs output base
      (coordinates lambda z Q (rawMatrix t.memory gen r n)) t f ticks := by
  apply product_stage scheme hq t pc args live lambda z hl hm injL injZ (fun i j=>(apart i j).symm)
  rw [qn,Matrix.neg_mul]
  exact coordinates_displacement lambda z Q _ apart

end NLARootGeneralAuxiliaryProduct
end
