module

public import SpectralRegularisation.Implementation.RootGeneralOriginalCacheWork
public import SpectralRegularisation.Implementation.RootGeneralOriginalInverseReadyWork

@[expose] public section

/-! Place all seven correction outputs consecutively above the stored final
inverse. Each pointer is computed from the two runtime ranks. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralGenerator
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootGeneralAuxiliaryProduct

structure CorrLayout where
  n : ℕ
  r : ℕ
  v : ℕ
  oldX : ℕ
  oldW : ℕ
  qptr : ℕ
  fptr : ℕ
  sptr : ℕ
  gen : ℕ
  wptr : ℕ
  base : ℕ

def CorrLayout.sh (g : CorrLayout) := g.base+2*g.n*g.r
def CorrLayout.sw (g : CorrLayout) := g.sh+2*g.n*g.v
def CorrLayout.gw (g : CorrLayout) := g.sw+2*g.v*g.n
def CorrLayout.fs (g : CorrLayout) := g.gw+2*g.r*g.n
def CorrLayout.diff (g : CorrLayout) := g.fs+2*g.r*g.n
def CorrLayout.delta (g : CorrLayout) := g.diff+2*g.r*g.n
def CorrLayout.endPtr (g : CorrLayout) := g.delta+2*g.n*g.n

structure CorrInputs (g : CorrLayout) (a : MachineState) : Prop where
  order : bank a 0=g.n
  rank : bank a 1001=g.r
  leftRank : bank a 1002=g.v
  oldX : bank a 1008=g.oldX
  oldW : bank a 1009=g.oldW
  q : bank a 1004=g.qptr
  f : bank a 1005=g.fptr
  s : bank a 1006=g.sptr
  gen : bank a 1012=g.gen
  w : bank a 45=g.wptr
  base : bank a 46=g.base

structure CorrBook (g : CorrLayout) (a : MachineState) : Prop extends CorrInputs g a where
  xq : bank a 47=g.base
  sh : bank a 48=g.sh
  sw : bank a 49=g.sw
  gw : bank a 50=g.gw
  fs : bank a 51=g.fs
  diff : bank a 52=g.diff
  delta : bank a 53=g.delta
  endPtr : bank a 54=g.endPtr
  words : bank a 63=2*g.n*g.r

structure CorrLive (g : CorrLayout) : Prop where
  oldX : g.oldX+2*g.n*g.n≤g.base
  oldW : g.oldW+2*g.n*g.n≤g.base
  q : g.qptr+2*g.n*g.r≤g.base
  f : g.fptr+2*g.r*g.v≤g.base
  s : g.sptr+2*g.n*g.v≤g.base
  gen : g.gen+2*g.r*g.n≤g.base
  w : g.wptr+2*g.n*g.n≤g.base

def correctionLayoutCode : List Assignment := [
  .literal 128060 0,.literal 128061 2,.mul 128062 128061 128000,.mul 128063 128062 129001,
  .mul 128064 128062 129002,.mul 128065 128062 128000,.add 128047 128046 128060,
  .add 128048 128047 128063,.add 128049 128048 128064,.add 128050 128049 128064,
  .add 128051 128050 128063,.add 128052 128051 128063,.add 128053 128052 128063,.add 128054 128053 128065]

theorem corr_layout_frame (s : MachineState) (i : ℕ) (hi : i<128047 ∨ 128066 ≤ i) :
    (run correctionLayoutCode s).indices i=s.indices i := by
  apply run_index_outside
  intro e he
  have bounds : ∀ a ∈ correctionLayoutCode,128047≤destination a ∧ destination a≤128065 := by decide
  have := bounds e he
  omega

theorem CorrBook.transfer {g : CorrLayout} {s f : MachineState} (h : CorrBook g s)
    (same : ∀ i,128000 ≤ i → f.indices i=s.indices i) : CorrBook g f := by
  have eqb (i : ℕ) : bank f i=bank s i:=same _ (by omega)
  refine ⟨⟨(eqb 0).trans h.order,
    (eqb 1001).trans h.rank,
    (eqb 1002).trans h.leftRank,
    (eqb 1008).trans h.oldX,
    (eqb 1009).trans h.oldW,
    (eqb 1004).trans h.q,
    (eqb 1005).trans h.f,
    (eqb 1006).trans h.s,
    (eqb 1012).trans h.gen,
    (eqb 45).trans h.w,
    (eqb 46).trans h.base⟩,
    (eqb 47).trans h.xq,
    (eqb 48).trans h.sh,
    (eqb 49).trans h.sw,
    (eqb 50).trans h.gw,
    (eqb 51).trans h.fs,
    (eqb 52).trans h.diff,
    (eqb 53).trans h.delta,
    (eqb 54).trans h.endPtr,
    (eqb 63).trans h.words⟩

theorem corr_layout {g : CorrLayout} (s : MachineState) (h : CorrInputs g s) :
    CorrBook g (run correctionLayoutCode s) := by
  let t:=run correctionLayoutCode s
  have lo (i : ℕ) (hi : i < 47 ∨ 66 ≤ i) : bank t i=bank s i :=
    corr_layout_frame s (128000+i) (by omega)
  have b : CorrInputs g t:=
    ⟨(lo 0 (by decide)).trans h.order,
     (lo 1001 (by decide)).trans h.rank,
     (lo 1002 (by decide)).trans h.leftRank,
     (lo 1008 (by decide)).trans h.oldX,
     (lo 1009 (by decide)).trans h.oldW,
     (lo 1004 (by decide)).trans h.q,
     (lo 1005 (by decide)).trans h.f,
     (lo 1006 (by decide)).trans h.s,
     (lo 1012 (by decide)).trans h.gen,
     (lo 45 (by decide)).trans h.w,
     (lo 46 (by decide)).trans h.base⟩
  have eqs:=NLANaturalIndexSSA.run_equations correctionLayoutCode (by decide) s
  have z : bank t 60=0:=eqs (.literal 128060 0) (by decide)
  have two : bank t 61=2:=eqs (.literal 128061 2) (by decide)
  have mul (d i j : ℕ) (m : Assignment.mul (128000+d) (128000+i) (128000+j) ∈ correctionLayoutCode) :
      bank t d=bank t i*bank t j:=eqs _ m
  have add (d i j : ℕ) (m : Assignment.add (128000+d) (128000+i) (128000+j) ∈ correctionLayoutCode) :
      bank t d=bank t i+bank t j:=eqs _ m
  have dn : bank t 62=2*g.n:=by rw [mul 62 61 0 (by decide),two,b.order]
  have nr : bank t 63=2*g.n*g.r:=by rw [mul 63 62 1001 (by decide),dn,b.rank]
  have ns : bank t 64=2*g.n*g.v:=by rw [mul 64 62 1002 (by decide),dn,b.leftRank]
  have nn : bank t 65=2*g.n*g.n:=by rw [mul 65 62 0 (by decide),dn,b.order]
  have a : bank t 47=g.base:=by rw [add 47 46 60 (by decide),b.base,z,Nat.add_zero]
  have sh : bank t 48=g.sh:=by rw [add 48 47 63 (by decide),a,nr]; rfl
  have sw : bank t 49=g.sw:=by rw [add 49 48 64 (by decide),sh,ns]; rfl
  have gw : bank t 50=g.gw:=by rw [add 50 49 64 (by decide),sw,ns];dsimp [CorrLayout.gw];ring
  have fs : bank t 51=g.fs:=by rw [add 51 50 63 (by decide),gw,nr];dsimp [CorrLayout.fs];ring
  have df : bank t 52=g.diff:=by rw [add 52 51 63 (by decide),fs,nr];dsimp [CorrLayout.diff];ring
  have dl : bank t 53=g.delta:=by rw [add 53 52 63 (by decide),df,nr];dsimp [CorrLayout.delta];ring
  have en : bank t 54=g.endPtr:=by rw [add 54 53 65 (by decide),dl,nn];rfl
  exact ⟨b,a,sh,sw,gw,fs,df,dl,en,nr⟩

end NLARootGeneralGenerator
end
