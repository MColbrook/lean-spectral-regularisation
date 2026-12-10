module

public import SpectralRegularisation.Implementation.RootGeneralOriginalInverseLayoutWork
public import SpectralRegularisation.Implementation.RootGeneralSquareThinWork
public import SpectralRegularisation.Implementation.RootGeneralAuxiliaryRightProductWork
public import SpectralRegularisation.Implementation.RootGeneralGeneratorLeftWork
public import SpectralRegularisation.Implementation.RootChargedChainEndpointWork

@[expose] public section

/-! Compute VQ and GV with the ordinary rectangular kernels, then use
the resulting generators in the FFT kernel for V W₀. The caller supplies
the inverse displacement already proved for the physical V. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralInverse
open Matrix DeterministicSpectralRegularisation NLARootGeneralAuxiliaryLayout NLARootGeneralAuxiliaryProduct
  NLAFFTClientCauchyDenseCanonicalData NLAFFTClientStoredCandidatePrefix NLAFFTClientStoredCandidateMatrixPrefix
  NLAFFTClientCauchyDenseTailData NLAUniformMatrixScheduler NLARootGeneralGenerator

def originalWSources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program :=
  [NLARootGeneralSquareThin.program scheme 1 42 4 43,NLARootGeneralAuxiliaryRight.program scheme 1 42 5 44,
   callProgram wPorts scheme]
def originalWSize {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) := programSize (originalWSources scheme)
def originalWProgram {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  chainCode (originalWSources scheme) 0 (originalWSize scheme)++[.halt]
def originalWClock (q R : ℕ) (g : Layout) (anchor : ℕ) :=
  (7+NLADenseSkinnyRoot.rootClock q R g.n g.r)+(7+NLASkinnyDenseProgram.rootClock q R g.n g.r)+
    (12+wholeClock 32 q R g.n g.r g.n (wEnd g anchor))+3

theorem original_w {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    {g : Layout} {anchor oldW : ℕ} {l z : Fin g.n → ℂ} {Q : Matrix (Fin g.n) (Fin g.r) ℂ}
    {G : Matrix (Fin g.r) (Fin g.n) ℂ} (s : MachineState) (pc : s.pc=0)
    (bk : WBook g anchor oldW s) (live : Live g) (ha : g.endPtr ≤ anchor)
    (old : oldW+2*g.n*g.n ≤ g.front) (words : Words g l z Q G s) (guards : Guards l z)
    (qword : rawMatrix s.memory g.qptr g.n g.r=Q) (V : CMatrix g.n)
    (vword : rawMatrix s.memory (coordinateInverseAddr g.n anchor) g.n g.n=V)
    (disp : diagonal z*V-V*diagonal l=(V*Q)*(G*V)) :
    ∃ t f, Step (originalWProgram scheme) (originalWClock q R g anchor) (recoveryEnd g.n anchor) s f t ∧
      rawMatrix f.memory (wAddr g anchor) g.n g.n=V*rawMatrix s.memory oldW g.n g.n := by
  have frontier : g.cauchy ≤ recoveryEnd g.n anchor := by
    dsimp [Layout.endPtr,Layout.auxiliary,Layout.coordinates] at ha
    dsimp [recoveryEnd,coordinateInverseAddr,leftProductAddr,firstTransposeAddr,ukAddr]
    omega
  have top : g.front ≤ g.cauchy := by
    dsimp [Layout.cauchy,Layout.spare,Layout.identity,Layout.negative,Layout.ones,Layout.right];omega
  have gap1 : recoveryEnd g.n anchor+2*g.n*g.r=gvAddr g anchor:=rfl
  have gap2 : gvAddr g anchor+2*g.n*g.r=wAddr g anchor:=rfl
  have gap3 : wAddr g anchor+2*g.n*g.n=wEnd g anchor:=rfl
  have denseArgs : NLADenseSkinnySetup.RawInputs g.n g.r (coordinateInverseAddr g.n anchor)
      g.qptr (recoveryEnd g.n anchor) (NLANaturalIndexCode.run (NLARootGeneralSquareThin.args 1 42 4 43) s) := by
    simpa only [bk.order,bk.rank,bk.inverse,bk.qptr,bk.left] using NLARootGeneralSquareThin.arg_values 1 42 4 43 s
  obtain ⟨ta,a,ea,haa,ca,va,ma,ia,ra⟩:=NLARootGeneralSquareThin.multiply scheme hq 1 42 4 43 s pc denseArgs
  let a0:={a with pc:=0}
  have ba : WBook g anchor oldW a0:=bk.transfer (fun i hi=>ia i (by omega))
  have pa : Prefix (recoveryEnd g.n anchor) s a0:=ma
  have rargs : NLASkinnyDenseProgram.Inputs g.n g.r (coordinateInverseAddr g.n anchor)
      g.gen (gvAddr g anchor) (NLANaturalIndexCode.run (NLARootGeneralAuxiliaryRight.args 1 42 5 44) a0) := by
    simpa only [ba.order,ba.rank,ba.inverse,ba.gen,ba.right] using NLARootGeneralAuxiliaryRight.arg_values 1 42 5 44 a0
  obtain ⟨tb,b,eb,hab,cb,vb,mb,ib,rb⟩:=NLARootGeneralAuxiliaryRight.multiply scheme hq 1 42 5 44 a0 rfl rargs
  let b0:={b with pc:=0}
  have bb : WBook g anchor oldW b0:=ba.transfer (fun i hi=>ib i (by omega))
  have pb : Prefix (gvAddr g anchor) a0 b0:=mb
  have pab : Prefix (recoveryEnd g.n anchor) s b0:=fun x hx=>(pb x (by omega)).trans (pa x hx)
  have wb : Words g l z Q G b0:=words.transfer live (fun x hx=>pab x (hx.trans_le frontier))
  have genA : rawMatrix a0.memory g.gen g.r g.n=G :=
    (rawMatrix_prefix _ _ _ _ _ _ pa (live.gen.trans (top.trans frontier))).trans words.generator
  have invA : rawMatrix a0.memory (coordinateInverseAddr g.n anchor) g.n g.n=V :=
    (rawMatrix_prefix _ _ _ _ _ _ pa (by rfl)).trans vword
  have leftB : rawMatrix b0.memory (recoveryEnd g.n anchor) g.n g.r=V*Q := by
    rw [rawMatrix_prefix _ _ _ _ _ _ pb (le_of_eq gap1)]
    change rawMatrix a.memory _ _ _=_
    rw [va,vword,qword]
  have rightB : rawMatrix b0.memory (gvAddr g anchor) g.r g.n=G*V := by
    change rawMatrix b.memory _ _ _=_
    rw [vb,genA,invA]
  have args : Args g.n g.r g.n g.query g.lambda (recoveryEnd g.n anchor) (gvAddr g anchor)
      oldW (wAddr g anchor) (wEnd g anchor) (NLANaturalIndexCode.run (argCode wPorts) b0) := by
    simpa only [wPorts,bb.order,bb.rank,bb.query,bb.lambda,bb.left,bb.right,bb.oldInverse,bb.output,bb.endPtr]
      using arg_values wPorts b0
  obtain ⟨tc,c,hc⟩:=call_correct wPorts scheme hq b0 rfl args (w_spans live ha old)
    z l wb.query wb.lambda guards.querySimple guards.oldSimple (fun i j=>guards.apart j i) V
    (by rw [leftB,rightB];exact disp)
  have rhs : rawMatrix b0.memory oldW g.n g.n=rawMatrix s.memory oldW g.n g.n :=
    rawMatrix_prefix _ _ _ _ _ _ pab (old.trans (top.trans frontier))
  let ticks:=ta+1+(tb+1+(tc+1+0))
  have st : {s with pc:=0}=s := by rw [←pc]
  have trace : ChainExecution (originalWSources scheme) s ticks c :=
    .cons _ _ s a c ta _ (st.symm ▸ ea) haa (.cons _ _ a b c tb _ eb hab
      (.cons _ [] b c c tc 0 hc.execution hc.halted (.nil c)))
  have run:=NLARootChargedChainEndpoint.chain_executes (originalWSources scheme) (originalWSize scheme)
    (by simp [originalWSources]) s c ticks pc trace
  let f:={c with pc:=originalWSize scheme}
  have halt : Halted (originalWProgram scheme) f := by
    have stop:=instruction_at_prefix (chainCode (originalWSources scheme) 0 (originalWSize scheme)) [] .halt
    rw [chainCode_length] at stop
    simpa only [Halted,originalWProgram,f,originalWSize,programSize] using stop
  refine ⟨ticks,f,⟨run,halt,?_,?_,?_,?_⟩,?_⟩
  · have ct:=hc.clock;dsimp only [ticks,originalWClock];omega
  · intro x hx
    exact (hc.memory x (by omega) (Or.inl (by omega))).trans (pab x hx)
  · intro i hi
    exact (hc.indices i (by omega)).trans ((ib i (by omega)).trans (ia i (by omega)))
  · intro i hi
    exact (hc.reals i hi).trans ((rb i (by omega)).trans (ra i (by omega)))
  · change rawMatrix c.memory _ _ _=_
    rw [hc.product,rhs]

end NLARootGeneralInverse
end
