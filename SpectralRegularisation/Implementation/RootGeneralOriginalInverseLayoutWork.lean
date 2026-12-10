module

public import SpectralRegularisation.Implementation.RootGeneralInverseLayoutWork
public import SpectralRegularisation.Implementation.RootGeneralAuxiliaryWordsWork

@[expose] public section

/-! Pointers for computing W=V W₀. The two short products VQ and GV share
the width of the original reference update. All three outputs occupy
disjoint intervals after the recovered inverse V. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralInverse
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLARootGeneralAuxiliaryLayout
  NLARootGeneralAuxiliaryProduct

def gvAddr (g : Layout) (anchor : ℕ) := recoveryEnd g.n anchor+2*g.n*g.r
def wAddr (g : Layout) (anchor : ℕ) := gvAddr g anchor+2*g.n*g.r
def wEnd (g : Layout) (anchor : ℕ) := wAddr g anchor+2*g.n*g.n
def wLayoutCode : List Assignment := [
  .add 128044 128043 128010,.add 128045 128044 128010,.add 128046 128045 128011]
def wPorts : Ports := ⟨0,1,0,3,2,43,44,1009,45,46⟩

structure WBook (g : Layout) (anchor oldW : ℕ) (s : MachineState) : Prop where
  order : bank s 0=g.n
  rank : bank s 1=g.r
  lambda : bank s 2=g.lambda
  query : bank s 3=g.query
  qptr : bank s 4=g.qptr
  gen : bank s 5=g.gen
  inverse : bank s 42=coordinateInverseAddr g.n anchor
  left : bank s 43=recoveryEnd g.n anchor
  right : bank s 44=gvAddr g anchor
  output : bank s 45=wAddr g anchor
  endPtr : bank s 46=wEnd g anchor
  oldInverse : bank s 1009=oldW

theorem w_layout_frame (s : MachineState) (i : ℕ) (hi : i < 128044 ∨ 128047 ≤ i) :
    (run wLayoutCode s).indices i=s.indices i := by
  apply run_index_outside
  intro e he
  have bounds : ∀ a ∈ wLayoutCode, 128044 ≤ destination a ∧ destination a < 128047 := by decide
  have := bounds e he
  omega

theorem w_layout {g : Layout} {anchor oldW : ℕ} (s : MachineState) (b : RecoveryBook g anchor s)
    (old : bank s 1009=oldW) : WBook g anchor oldW (run wLayoutCode s) := by
  let t:=run wLayoutCode s
  have cp (i : ℕ) (hi : i < 44 ∨ 47 ≤ i) : bank t i=bank s i:=w_layout_frame s _ (by rcases hi with hi|hi <;> omega)
  have eqs:=NLANaturalIndexSSA.run_equations wLayoutCode (by decide) s
  have adds (d i j : ℕ) (hm : Assignment.add (128000+d) (128000+i) (128000+j) ∈ wLayoutCode) :
      bank t d=bank t i+bank t j:=eqs _ hm
  have left : bank t 43=recoveryEnd g.n anchor:=(cp 43 (by decide)).trans b.finish
  have rect : bank t 10=2*g.n*g.r:=(cp 10 (by decide)).trans b.toBook.rectangle
  have square : bank t 11=2*g.n*g.n:=(cp 11 (by decide)).trans b.toBook.square
  have right : bank t 44=gvAddr g anchor:=(adds 44 43 10 (by decide)).trans (congrArg₂ (·+·) left rect)
  have output : bank t 45=wAddr g anchor:=(adds 45 44 10 (by decide)).trans (congrArg₂ (·+·) right rect)
  exact ⟨(cp 0 (by decide)).trans b.toBook.order,(cp 1 (by decide)).trans b.toBook.rank,
    (cp 2 (by decide)).trans b.toBook.lambda,(cp 3 (by decide)).trans b.toBook.query,
    (cp 4 (by decide)).trans b.toBook.qptr,(cp 5 (by decide)).trans b.toBook.gen,
    (cp 42 (by decide)).trans b.coordinateInverse,left,right,output,
    (adds 46 45 11 (by decide)).trans (congrArg₂ (·+·) output square),(cp 1009 (by decide)).trans old⟩

theorem WBook.transfer {g : Layout} {a w : ℕ} {s f : MachineState} (b : WBook g a w s)
    (h : ∀ i, 128000 ≤ i → f.indices i=s.indices i) : WBook g a w f := by
  have cp (i : ℕ) : bank f i=bank s i:=h _ (by omega)
  exact ⟨(cp 0).trans b.order,(cp 1).trans b.rank,(cp 2).trans b.lambda,(cp 3).trans b.query,
    (cp 4).trans b.qptr,(cp 5).trans b.gen,(cp 42).trans b.inverse,(cp 43).trans b.left,
    (cp 44).trans b.right,(cp 45).trans b.output,(cp 46).trans b.endPtr,(cp 1009).trans b.oldInverse⟩

theorem w_spans {g : Layout} {anchor oldW : ℕ} (live : Live g) (ha : g.endPtr ≤ anchor)
    (old : oldW+2*g.n*g.n ≤ g.front) :
    NLACauchyDenseDomain.SourcesBefore g.n g.r g.n g.query g.lambda (recoveryEnd g.n anchor)
      (gvAddr g anchor) oldW (wAddr g anchor) (wEnd g anchor) := by
  rcases live with ⟨hl,hz,hq,hg⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [wEnd,wAddr,gvAddr,recoveryEnd,coordinateInverseAddr,leftProductAddr,firstTransposeAddr,ukAddr,
      Layout.endPtr,Layout.auxiliary,Layout.coordinates,Layout.cauchy,Layout.spare,Layout.identity,
      Layout.negative,Layout.ones,Layout.right] at ha ⊢ <;> nlinarith only [ha,old,hl,hz]

end NLARootGeneralInverse
end
