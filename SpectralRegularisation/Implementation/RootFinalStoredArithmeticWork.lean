module

public import SpectralRegularisation.Implementation.RootFinalStoredStagesWork

@[expose] public section

/-! Compute E=X diag(z) W-A in a fresh square array. The same stored A, X,
W and z remain available when the output copies begin. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFinalStoredOutput
open Matrix DeterministicSpectralRegularisation NLARootFinalAssemblyViews NLAMatrixMemoryRefinement
  NLAUniformMatrixScheduler

def arithmeticSources (p : Program) := [diagProgram,squareProgram p 50002 50012 50013,
  squareProgram p 50013 50003 50014,subProgram]
def arithmeticSize (p : Program) := programSize (arithmeticSources p)
def arithmeticProgram (p : Program) := chainCode (arithmeticSources p) 0 (arithmeticSize p)++[.halt]
def arithmeticClock (g : Layout) (C : ℝ) : ℝ :=
  (4+(1000*(g.n+1)^2 : ℕ))+(5+C*((max 1 g.n:ℕ):ℝ)^(3:ℝ))+
    (5+C*((max 1 g.n:ℕ):ℝ)^(3:ℝ))+(5+(9*g.square+7 : ℕ))+4

theorem compute_perturbation {g : Layout} {q R : ℕ} {C : ℝ} {p : Program}
    (spec : NLAExternalUniformMatrixBackend.StandaloneSpec p q R 3 C)
    (s : MachineState) (pc : s.pc=0) (bs : Book g s) (live : Live g) :
    ∃ t f, Step (arithmeticProgram p) (arithmeticClock g C) g.front s f t ∧
      readMatrix f.memory g.front g.n=
        readMatrix s.memory g.x g.n*diagonal (fun i : Fin g.n=>readComplex s.memory g.z i.val)*
        readMatrix s.memory g.w g.n-readMatrix s.memory g.a g.n := by
  have front : g.front ≤ g.diag := by dsimp [Layout.diag,Layout.wHigh,Layout.xHigh,Layout.zHigh];omega
  have dxd : g.diag+g.square=g.xd:=rfl
  have xdr : g.xd+g.square=g.reconstruction:=rfl
  obtain ⟨ta,a,aa,dval⟩:=diag_call s pc bs live
  let a0:={a with pc:=0}
  have ba : Book g a0:=bs.transfer aa.idx
  obtain ⟨tb,b,bb,bval⟩:=square_call spec a0 rfl ba 50002 50012 50013 (by decide) (by decide) (by decide)
  rw [ba.xd] at bb bval
  rw [ba.x,ba.diag] at bval
  let b0:={b with pc:=0}
  have bc : Book g b0:=ba.transfer bb.idx
  obtain ⟨tc,c,cc,cval⟩:=square_call spec b0 rfl bc 50013 50003 50014 (by decide) (by decide) (by decide)
  rw [bc.reconstruction] at cc cval
  rw [bc.xd,bc.w] at cval
  let c0:={c with pc:=0}
  have bd : Book g c0:=bc.transfer cc.idx
  obtain ⟨td,d,dd,dout⟩:=sub_call c0 rfl bd live
  have pB : Lower g.front s b0:=fun i hi=>(bb.mem i (by omega)).trans (aa.mem i (by omega))
  have pC : Lower g.front s c0:=fun i hi=>(cc.mem i (by omega)).trans (pB i hi)
  have xA : readMatrix a0.memory g.x g.n=readMatrix s.memory g.x g.n :=
    readMatrix_below_frame _ _ _ _ _ (live.x.trans front) aa.mem
  have wB : readMatrix b0.memory g.w g.n=readMatrix s.memory g.w g.n :=
    readMatrix_below_frame _ _ _ _ _ live.w pB
  have aC : readMatrix c0.memory g.a g.n=readMatrix s.memory g.a g.n :=
    readMatrix_below_frame _ _ _ _ _ live.a pC
  have rd : readMatrix c0.memory g.reconstruction g.n=
      readMatrix s.memory g.x g.n*diagonal (fun i : Fin g.n=>readComplex s.memory g.z i.val)*readMatrix s.memory g.w g.n := by
    change readMatrix c.memory _ _=_
    rw [cval,wB]
    change readMatrix b.memory _ _*_=_
    rw [bval,xA]
    change _*readMatrix a.memory _ _*_=_
    rw [dval]
  let ticks:=ta+1+(tb+1+(tc+1+(td+1+0)))
  have start : {s with pc:=0}=s := by rw [←pc]
  have trace : ChainExecution (arithmeticSources p) s ticks d :=
    .cons _ _ s a d ta _ (start.symm ▸ aa.run) aa.halt
      (.cons _ _ a b d tb _ bb.run bb.halt (.cons _ _ b c d tc _ cc.run cc.halt
        (.cons _ [] c d d td 0 dd.run dd.halt (.nil d))))
  have ex:=NLARootChargedChainEndpoint.chain_executes (arithmeticSources p) (arithmeticSize p)
    (by simp [arithmeticSources]) s d ticks pc trace
  let f:={d with pc:=arithmeticSize p}
  have halt : Halted (arithmeticProgram p) f := by
    have stop:=instruction_at_prefix (chainCode (arithmeticSources p) 0 (arithmeticSize p)) [] .halt
    rw [chainCode_length] at stop
    simpa only [Halted,arithmeticProgram,f,arithmeticSize,programSize] using stop
  refine ⟨ticks,f,⟨ex,halt,?_,fun i hi=>(dd.mem i hi).trans (pC i hi),?_⟩,?_⟩
  · have ca:=aa.clock;have cb:=bb.clock;have cc':=cc.clock;have cd:=dd.clock
    dsimp only [ticks,arithmeticClock];push_cast at ca cb cc' cd ⊢;linarith
  · intro i hi
    exact (dd.idx i hi).trans ((cc.idx i hi).trans ((bb.idx i hi).trans (aa.idx i hi)))
  · change readMatrix d.memory _ _=_
    rw [dout,rd,aC]

end NLARootFinalStoredOutput
end
