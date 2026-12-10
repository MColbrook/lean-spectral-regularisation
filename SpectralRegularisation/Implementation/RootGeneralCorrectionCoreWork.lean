module

public import SpectralRegularisation.Implementation.RootGeneralCorrectionKernelsWork
public import SpectralRegularisation.Implementation.RootGeneralGeneratorExecutionWork

@[expose] public section

/-! Seven charged kernels realize the thin correction formula. Each matrix
appearing on the right is read from the corresponding original source
or final-inverse pointer at the start of this execution. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
namespace NLARootGeneralGenerator
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLAFFTClientCauchyDenseCanonicalData
  NLAFFTClientStoredCandidatePrefix NLAFFTClientStoredCandidateMatrixPrefix

def correctionKernels {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) : List Program :=
  [NLARootGeneralSquareThin.program sch 1001 1008 1004 47,adjProgram,
   NLARootGeneralAuxiliaryRight.program sch 1002 1009 48 49,NLARootGeneralAuxiliaryRight.program sch 1001 45 1012 50,
   rectProgram,subProgram,finalThinProgram sch]

def correctionCore {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) : Program :=
  chainCode (correctionKernels sch) 0 (programSize (correctionKernels sch))++[.halt]

def correctionCoreClock (q R : ℕ) (g : CorrLayout) :=
  7+(7+NLADenseSkinnyRoot.rootClock q R g.n g.r)+(6+80*(g.n+g.v+1)^2)+
    (7+NLASkinnyDenseProgram.rootClock q R g.n g.v)+(7+NLASkinnyDenseProgram.rootClock q R g.n g.r)+
    (8+NLAGeneralRectangularProductProgram.clock g.r g.n g.v)+(6+(18*g.r*g.n+7))+
    (7+NLAUniformThinProductRoot.rootClock q R g.n g.r)

theorem extend_prefix {p : Program} {budget frontier cut t : ℕ} {start s f : MachineState}
    (h : Step p budget frontier s f t) (old : Prefix cut start s) (hc : cut≤frontier) :
    Prefix cut start {f with pc:=0} := fun x hx=>(h.memory x (hx.trans_le hc)).trans (old x hx)

theorem corr_core {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q) {g : CorrLayout}
    (s : MachineState) (pc : s.pc=0) (book : CorrBook g s) (live : CorrLive g) :
    let A:=rawMatrix s.memory g.oldX g.n g.n*rawMatrix s.memory g.qptr g.n g.r
    let L:=(rawMatrix s.memory g.sptr g.n g.v)ᴴ*rawMatrix s.memory g.oldW g.n g.n
    let H:=rawMatrix s.memory g.gen g.r g.n*rawMatrix s.memory g.wptr g.n g.n
    let F:=rawMatrix s.memory g.fptr g.r g.v
    ∃ t f,Step (correctionCore sch) (correctionCoreClock q R g) g.base s f t ∧
      rawMatrix f.memory g.delta g.n g.n=A*(H-F*L) := by
  obtain ⟨s1,s2,s3,s4,s5,s6,_⟩:=bounds g
  obtain ⟨ta,a,ha,va⟩:=corr_square sch hq s pc book
  let a0:={a with pc:=0}
  have ba : CorrBook g a0:=book.transfer ha.indices
  have pa : Prefix g.base s a0:=ha.memory
  obtain ⟨tb,b,hb,vb⟩:=corr_adjoint_at a0 rfl ba
  let b0:={b with pc:=0}
  have bb : CorrBook g b0:=ba.transfer hb.indices
  have pb:=extend_prefix hb pa s1
  have oldS:=rawMatrix_prefix _ _ _ _ _ _ pa live.s
  have vb' : rawMatrix b0.memory g.sh g.v g.n=(rawMatrix s.memory g.sptr g.n g.v)ᴴ :=
    vb.trans (congrArg Matrix.conjTranspose oldS)
  obtain ⟨tc,c,hc,vc⟩:=corr_old_left sch hq b0 rfl bb
  let c0:={c with pc:=0}
  have bc : CorrBook g c0:=bb.transfer hc.indices
  have pbc:=s1.trans s2
  have pc0:=extend_prefix hc pb pbc
  have oldW:=rawMatrix_prefix _ _ _ _ _ _ pb live.oldW
  have vc' := vc.trans (congrArg₂ (·*·) vb' oldW)
  obtain ⟨td,d,hd,vd⟩:=corr_new_right sch hq c0 rfl bc
  let d0:={d with pc:=0}
  have bd : CorrBook g d0:=bc.transfer hd.indices
  have pd:=extend_prefix hd pc0 (pbc.trans s3)
  have oldG:=rawMatrix_prefix _ _ _ _ _ _ pc0 live.gen
  have oldPW:=rawMatrix_prefix _ _ _ _ _ _ pc0 live.w
  have vd':=vd.trans (congrArg₂ (·*·) oldG oldPW)
  obtain ⟨te,e,he,ve⟩:=corr_rect_at d0 rfl bd live
  let e0:={e with pc:=0}
  have be : CorrBook g e0:=bd.transfer he.indices
  have oldF:=rawMatrix_prefix _ _ _ _ _ _ pd live.f
  have vsw : rawMatrix d0.memory g.sw g.v g.n=(rawMatrix s.memory g.sptr g.n g.v)ᴴ*rawMatrix s.memory g.oldW g.n g.n :=
    (carry_matrix hd (ptr:=g.sw) (r:=g.v) (c:=g.n) (by rfl)).trans vc'
  have ve':=ve.trans (congrArg₂ (·*·) oldF vsw)
  obtain ⟨tf,f,hf,vf⟩:=corr_subtract_at e0 rfl be
  let f0:={f with pc:=0}
  have bf : CorrBook g f0:=be.transfer hf.indices
  have vgw:=(carry_matrix he (ptr:=g.gw) (r:=g.r) (c:=g.n) (by rfl)).trans vd'
  have vf':=vf.trans (congrArg₂ (·-·) vgw ve')
  obtain ⟨th,h,hh,vh⟩:=corr_final_at sch hq f0 rfl bf
  have abs : Prefix g.sh a0 b0:=hb.memory
  have ac:=extend_prefix hc abs s2
  have ad:=extend_prefix hd ac (s2.trans s3)
  have ae:=extend_prefix he ad (s2.trans (s3.trans s4))
  have af:=extend_prefix hf ae (s2.trans (s3.trans (s4.trans s5)))
  have vx:=(rawMatrix_prefix g.sh g.base g.n g.r a0 f0 af (by rfl)).trans va
  have answer:=vh.trans (congrArg₂ (·*·) vx vf')
  let ticks:=ta+1+(tb+1+(tc+1+(td+1+(te+1+(tf+1+(th+1+0))))))
  have st : {s with pc:=0}=s := by rw [←pc]
  have trace : ChainExecution (correctionKernels sch) s ticks h :=
    .cons _ _ s a h ta _ (st.symm ▸ ha.execution) ha.halted
      (.cons _ _ a b h tb _ hb.execution hb.halted
      (.cons _ _ b c h tc _ hc.execution hc.halted
      (.cons _ _ c d h td _ hd.execution hd.halted
      (.cons _ _ d e h te _ he.execution he.halted
      (.cons _ _ e f h tf _ hf.execution hf.halted
      (.cons _ [] f h h th 0 hh.execution hh.halted (.nil h)))))))
  have run:=NLARootChargedChainEndpoint.chain_executes (correctionKernels sch) (programSize (correctionKernels sch))
    (by simp [correctionKernels]) s h ticks pc trace
  let h0:={h with pc:=programSize (correctionKernels sch)}
  have halt : Halted (correctionCore sch) h0 := by
    have stop:=instruction_at_prefix (chainCode (correctionKernels sch) 0 (programSize (correctionKernels sch))) [] .halt
    rw [chainCode_length] at stop
    simpa only [Halted,correctionCore,h0,programSize] using stop
  refine ⟨ticks,h0,⟨run,halt,?_,?_,?_,?_⟩,answer⟩
  · have ca:=ha.clock;have cb:=hb.clock;have cc:=hc.clock;have cd:=hd.clock
    have ce:=he.clock;have cf:=hf.clock;have ch:=hh.clock
    dsimp only [ticks,correctionCoreClock];omega
  · have pe:=extend_prefix he pd (pbc.trans (s3.trans s4))
    have pf:=extend_prefix hf pe (pbc.trans (s3.trans (s4.trans s5)))
    exact extend_prefix hh pf (pbc.trans (s3.trans (s4.trans (s5.trans s6))))
  · intro i hi
    exact (hh.indices i hi).trans ((hf.indices i hi).trans ((he.indices i hi).trans ((hd.indices i hi).trans
      ((hc.indices i hi).trans ((hb.indices i hi).trans (ha.indices i hi))))))
  · intro i hi
    exact (hh.reals i hi).trans ((hf.reals i hi).trans ((he.reals i hi).trans ((hd.reals i hi).trans
      ((hc.reals i hi).trans ((hb.reals i hi).trans (ha.reals i hi))))))

end NLARootGeneralGenerator
end
