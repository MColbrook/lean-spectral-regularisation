module

public import SpectralRegularisation.Implementation.RootGeneralInverseRecoveryCallsWork
public import SpectralRegularisation.Implementation.RootGeneralInverseAlgebraWork
public import SpectralRegularisation.Implementation.RootGeneralGeneratorTransposeWork
public import SpectralRegularisation.Implementation.RootChargedChainEndpointWork

@[expose] public section

/-! Executable recovery of Y⁻¹ from K=(LYU)⁻¹. All five calls use addresses
computed by the recovery layout and the FFT/transpose routines read their
previous results from memory. The bound charges all control transfers. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralInverse
open Matrix DeterministicSpectralRegularisation NLARootGeneralAuxiliaryProduct
  NLARootGeneralAuxiliaryLayout NLAFFTClientCauchyDenseCanonicalData NLAAuxiliaryCauchyNodes
  NLARootGeneralGenerator NLAFFTClientStoredCandidatePrefix NLAFFTClientStoredCandidateMatrixPrefix
  NLAFFTClientCauchyDenseTailData NLAUniformMatrixScheduler NLAStructuredCorrection
  NLARootGeneralCandidate NLAOrdinaryRectangularTransposeProgram

def recoverySources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program :=
  [tableProgram 0 0 31 (-1) NLAComplexConstantFill.fillProgram,callProgram upperInversePorts scheme,
   trProgram 0 0 39 40,callProgram transposedLeftPorts scheme,trProgram 0 0 41 42]
def recoverySize {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) := programSize (recoverySources scheme)
def recoveryProgram {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  chainCode (recoverySources scheme) 0 (recoverySize scheme)++[.halt]
def recoveryClock (q R n anchor : ℕ) :=
  (13+(6*n+4))+(12+wholeClock 32 q R n 1 n (firstTransposeAddr n anchor))+
    (6+transposeClock n n)+(12+wholeClock 32 q R n 1 n (coordinateInverseAddr n anchor))+
    (6+transposeClock n n)+5

theorem recover_program {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    {g : Layout} {anchor : ℕ} {l z : Fin g.n → ℂ} {Q : Matrix (Fin g.n) (Fin g.r) ℂ}
    {G : Matrix (Fin g.r) (Fin g.n) ℂ} (s : MachineState) (pc : s.pc=0)
    (book : RecoveryBook g anchor s) (live : NLARootGeneralAuxiliaryLayout.Live g) (ha : g.endPtr≤anchor)
    (words : Words g l z Q G s) (guards : Guards l z) :
    let L:=cauchyArray (shiftedNodes 8) l
    let U:=cauchyArray z (shiftedNodes 12)
    let K:=rawMatrix s.memory g.auxiliary g.n g.n
    ∃ t f,Step (recoveryProgram scheme) (recoveryClock q R g.n anchor) anchor s f t ∧
      rawMatrix f.memory (coordinateInverseAddr g.n anchor) g.n g.n=U*K*L := by
  let L:=cauchyArray (shiftedNodes 8) l
  let U:=cauchyArray z (shiftedNodes 12)
  let K:=rawMatrix s.memory g.auxiliary g.n g.n
  have pre : g.cauchy≤anchor := by dsimp [Layout.endPtr,Layout.auxiliary,Layout.coordinates] at ha;omega
  have h1 : anchor+2*g.n≤ukAddr g.n anchor := le_rfl
  have h2 : ukAddr g.n anchor+2*g.n*g.n≤firstTransposeAddr g.n anchor := by dsimp [firstTransposeAddr];omega
  have h3 : firstTransposeAddr g.n anchor+2*g.n*g.n≤leftProductAddr g.n anchor := le_rfl
  have h4 : leftProductAddr g.n anchor+2*g.n*g.n≤coordinateInverseAddr g.n anchor := by dsimp [coordinateInverseAddr];omega
  obtain ⟨ta,a,aa,wa⟩:=negative_ones g.n anchor s pc book.toBook.order book.anchor
  let a0:={a with pc:=0}
  have pa : Prefix anchor s a0 := fun x hx=>aa.memory x (Or.inl hx)
  have ba : RecoveryBook g anchor a0 := book.transfer aa.indices
  have wa0 : Words g l z Q G a0:=words.transfer live (fun x hx=>pa x (hx.trans_le pre))
  obtain ⟨tb,b,calledB⟩:=recover_upper_call scheme hq a0 rfl ba live ha wa0 guards
  have bb:=of_called calledB (by omega)
  let b0:={b with pc:=0}
  have bookB : RecoveryBook g anchor b0:=ba.transfer bb.indices
  have ub : rawMatrix b.memory (ukAddr g.n anchor) g.n g.n=U*K := by
    rw [calledB.product]
    have keep : rawMatrix a0.memory g.auxiliary g.n g.n=K := rawMatrix_prefix _ _ _ _ _ _ pa ha
    rw [keep]
  obtain ⟨tc,c,cc,wc⟩:=transpose_call 0 0 39 40 b0 rfl
    (by simpa only [bookB.toBook.order,bookB.uk,bookB.firstTranspose] using transpose_args 0 0 39 40 b0)
    (Or.inr (by dsimp [firstTransposeAddr];rw [Nat.mul_add];omega))
  let c0:={c with pc:=0}
  have bookC : RecoveryBook g anchor c0:=bookB.transfer cc.indices
  have bc : Prefix (ukAddr g.n anchor) a0 c0 := fun x hx=>
    (cc.memory x (by omega)).trans (bb.memory x hx)
  have ac : Prefix anchor s c0 := fun x hx=>(bc x (by omega)).trans (pa x hx)
  have wc0 : Words g l z Q G c0 := words.transfer live (fun x hx=>ac x (hx.trans_le pre))
  have neg : rawMatrix c0.memory anchor g.n 1= -onesColumn g.n :=
    (rawMatrix_prefix _ _ _ _ _ _ bc (by simpa only [Nat.mul_one] using h1)).trans wa
  obtain ⟨td,d,calledD⟩:=recover_left_call scheme hq c0 rfl bookC live ha wc0 guards neg
  have dd:=of_called calledD (by omega)
  let d0:={d with pc:=0}
  have bookD : RecoveryBook g anchor d0 := bookC.transfer dd.indices
  obtain ⟨te,e,ee,we⟩:=transpose_call 0 0 41 42 d0 rfl
    (by simpa only [bookD.toBook.order,bookD.leftProduct,bookD.coordinateInverse] using transpose_args 0 0 41 42 d0)
    (Or.inr (by dsimp [coordinateInverseAddr];rw [Nat.mul_add];omega))
  have ud : rawMatrix d0.memory (leftProductAddr g.n anchor) g.n g.n=L.transpose*(U*K).transpose := by
    change rawMatrix d.memory _ _ _=_
    rw [calledD.product]
    change L.transpose*rawMatrix c.memory _ _ _=_
    rw [wc]
    change L.transpose*(rawMatrix b.memory _ _ _).transpose=_
    rw [ub]
  have ue : rawMatrix e.memory (coordinateInverseAddr g.n anchor) g.n g.n=U*K*L := by
    rw [we,ud,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_transpose]
  let ticks:=ta+1+(tb+1+(tc+1+(td+1+(te+1+0))))
  have st : {s with pc:=0}=s := by rw [←pc]
  have trace : ChainExecution (recoverySources scheme) s ticks e :=
    .cons _ _ s a e ta _ (st.symm ▸ aa.execution) aa.halted
      (.cons _ _ a b e tb _ bb.execution bb.halted (.cons _ _ b c e tc _ cc.execution cc.halted
        (.cons _ _ c d e td _ dd.execution dd.halted (.cons _ [] d e e te 0 ee.execution ee.halted (.nil e)))))
  have run:=NLARootChargedChainEndpoint.chain_executes (recoverySources scheme) (recoverySize scheme)
    (by simp [recoverySources]) s e ticks pc trace
  let f:={e with pc:=recoverySize scheme}
  have halt : Halted (recoveryProgram scheme) f := by
    have stop:=instruction_at_prefix (chainCode (recoverySources scheme) 0 (recoverySize scheme)) [] .halt
    rw [chainCode_length] at stop
    simpa only [Halted,recoveryProgram,f,recoverySize,programSize] using stop
  refine ⟨ticks,f,⟨run,halt,?_,?_,?_,?_⟩,ue⟩
  · have ca:=aa.clock;have cb:=bb.clock;have cc':=cc.clock;have cd:=dd.clock;have ce:=ee.clock
    dsimp only [ticks,recoveryClock];change _ ≤ _+_+_+_+_+5;omega
  · intro x hx
    exact (ee.memory x (by omega)).trans ((dd.memory x (by omega)).trans (ac x hx))
  · intro i hi
    exact (ee.indices i hi).trans ((dd.indices i hi).trans ((cc.indices i hi).trans ((bb.indices i hi).trans (aa.indices i hi))))
  · intro i hi
    exact (ee.reals i hi).trans ((dd.reals i hi).trans ((cc.reals i hi).trans ((bb.reals i hi).trans (aa.reals i hi))))

end NLARootGeneralInverse
end
