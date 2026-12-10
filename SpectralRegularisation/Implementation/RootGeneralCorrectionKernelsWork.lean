module

public import SpectralRegularisation.Implementation.RootGeneralCorrectionLayoutWork
public import SpectralRegularisation.Implementation.RootGeneralCorrectionAdjointWork
public import SpectralRegularisation.Implementation.RootGeneralCorrectionRectWork
public import SpectralRegularisation.Implementation.RootGeneralCorrectionSubtractWork
public import SpectralRegularisation.Implementation.RootGeneralCorrectionFinalThinWork
public import SpectralRegularisation.Implementation.RootGeneralSquareThinWork
public import SpectralRegularisation.Implementation.RootGeneralGeneratorComposeWork
public import SpectralRegularisation.Implementation.RootGeneralAuxiliaryRightProductWork

@[expose] public section

/-! Connect the seven actual kernels to the persistent correction layout. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralGenerator
open Matrix DeterministicSpectralRegularisation NLARootGeneralAuxiliaryProduct
  NLAFFTClientCauchyDenseCanonicalData

theorem corr_square {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    {g : CorrLayout} (s : MachineState) (pc : s.pc=0) (b : CorrBook g s) :
    ∃ t f,Step (NLARootGeneralSquareThin.program sch 1001 1008 1004 47)
      (7+NLADenseSkinnyRoot.rootClock q R g.n g.r) g.base s f t ∧ rawMatrix f.memory g.base g.n g.r=
        rawMatrix s.memory g.oldX g.n g.n*rawMatrix s.memory g.qptr g.n g.r := by
  have ports:=NLARootGeneralSquareThin.arg_values 1001 1008 1004 47 s
  rw [b.order,b.rank,b.oldX,b.q,b.xq] at ports
  obtain ⟨t,f,ex,hh,ct,prod,mem,idx,reg⟩:=NLARootGeneralSquareThin.multiply sch hq _ _ _ _ s pc ports
  exact ⟨t,f,⟨ex,hh,ct,mem,fun i hi=>idx i (by omega),fun i hi=>reg i (by omega)⟩,prod⟩

theorem corr_old_left {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    {g : CorrLayout} (s : MachineState) (pc : s.pc=0) (b : CorrBook g s) :
    ∃ t f,Step (NLARootGeneralAuxiliaryRight.program sch 1002 1009 48 49)
      (7+NLASkinnyDenseProgram.rootClock q R g.n g.v) g.sw s f t ∧ rawMatrix f.memory g.sw g.v g.n=
        rawMatrix s.memory g.sh g.v g.n*rawMatrix s.memory g.oldW g.n g.n := by
  have ports:=NLARootGeneralAuxiliaryRight.arg_values 1002 1009 48 49 s
  rw [b.order,b.leftRank,b.oldW,b.sh,b.sw] at ports
  obtain ⟨t,f,ex,hh,ct,prod,mem,idx,reg⟩:=NLARootGeneralAuxiliaryRight.multiply sch hq _ _ _ _ s pc ports
  exact ⟨t,f,⟨ex,hh,ct,mem,fun i hi=>idx i (by omega),fun i hi=>reg i (by omega)⟩,prod⟩

theorem corr_new_right {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    {g : CorrLayout} (s : MachineState) (pc : s.pc=0) (b : CorrBook g s) :
    ∃ t f,Step (NLARootGeneralAuxiliaryRight.program sch 1001 45 1012 50)
      (7+NLASkinnyDenseProgram.rootClock q R g.n g.r) g.gw s f t ∧ rawMatrix f.memory g.gw g.r g.n=
        rawMatrix s.memory g.gen g.r g.n*rawMatrix s.memory g.wptr g.n g.n := by
  have ports:=NLARootGeneralAuxiliaryRight.arg_values 1001 45 1012 50 s
  rw [b.order,b.rank,b.w,b.gen,b.gw] at ports
  obtain ⟨t,f,ex,hh,ct,prod,mem,idx,reg⟩:=NLARootGeneralAuxiliaryRight.multiply sch hq _ _ _ _ s pc ports
  exact ⟨t,f,⟨ex,hh,ct,mem,fun i hi=>idx i (by omega),fun i hi=>reg i (by omega)⟩,prod⟩

theorem bounds (g : CorrLayout) :
    g.base≤g.sh ∧ g.sh≤g.sw ∧ g.sw≤g.gw ∧ g.gw≤g.fs ∧ g.fs≤g.diff ∧ g.diff≤g.delta ∧ g.delta≤g.endPtr := by
  dsimp [CorrLayout.sh,CorrLayout.sw,CorrLayout.gw,CorrLayout.fs,CorrLayout.diff,CorrLayout.delta,CorrLayout.endPtr]
  omega

theorem corr_adjoint_at {g : CorrLayout} (s : MachineState) (pc : s.pc=0) (b : CorrBook g s) :
    ∃ t f,Step adjProgram (6+80*(g.n+g.v+1)^2) g.sh s f t ∧
      rawMatrix f.memory g.sh g.v g.n=(rawMatrix s.memory g.sptr g.n g.v)ᴴ := by
  have h:=corr_adjoint s pc
  dsimp only at h
  rw [b.order,b.leftRank,b.s,b.sh] at h
  exact h

theorem corr_rect_at {g : CorrLayout} (s : MachineState) (pc : s.pc=0) (b : CorrBook g s) (live : CorrLive g) :
    ∃ t f,Step rectProgram (8+NLAGeneralRectangularProductProgram.clock g.r g.n g.v) g.fs s f t ∧
      rawMatrix f.memory g.fs g.r g.n=rawMatrix s.memory g.fptr g.r g.v*rawMatrix s.memory g.sw g.v g.n := by
  obtain ⟨a,c,d,e,_⟩:=bounds g
  have fspan:=live.f.trans (a.trans (c.trans (d.trans e)))
  have lspan : g.sw+2*g.v*g.n≤g.fs:=e
  have h:=corr_rect s pc (by simpa only [b.f,b.rank,b.leftRank,b.fs] using fspan)
      (by simpa only [b.sw,b.leftRank,b.order,b.fs] using lspan)
  dsimp only at h
  rw [b.order,b.rank,b.leftRank,b.f,b.sw,b.fs] at h
  exact h

theorem corr_subtract_at {g : CorrLayout} (s : MachineState) (pc : s.pc=0) (b : CorrBook g s) :
    ∃ t f,Step subProgram (6+(18*g.r*g.n+7)) g.diff s f t ∧ rawMatrix f.memory g.diff g.r g.n=
      rawMatrix s.memory g.gw g.r g.n-rawMatrix s.memory g.fs g.r g.n := by
  have left : g.gw+2*g.r*g.n≤g.diff:=(bounds g).2.2.2.2.1
  simpa only [b.gw,b.fs,b.diff] using corr_subtract s pc (r:=g.r) (n:=g.n)
    (by rw [b.words];ring) (by simpa only [b.gw,b.diff] using left) (by rw [b.fs,b.diff];rfl)

theorem corr_final_at {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q) {g : CorrLayout}
    (s : MachineState) (pc : s.pc=0) (b : CorrBook g s) :
    ∃ t f,Step (finalThinProgram sch) (7+NLAUniformThinProductRoot.rootClock q R g.n g.r) g.delta s f t ∧
      rawMatrix f.memory g.delta g.n g.n=rawMatrix s.memory g.base g.n g.r*rawMatrix s.memory g.diff g.r g.n := by
  have h:=corr_final_product sch hq s pc
  dsimp only at h
  rw [b.order,b.rank,b.xq,b.diff,b.delta] at h
  exact h

end NLARootGeneralGenerator
end
