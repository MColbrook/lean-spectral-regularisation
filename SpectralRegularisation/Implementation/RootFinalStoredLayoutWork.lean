module

public import SpectralRegularisation.Implementation.RootFinalAssemblyBackendStagesWork
public import SpectralRegularisation.Implementation.RootFinalAssemblyViewsWork
public import SpectralRegularisation.Implementation.RootDiagonalMatrixExecutionWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork
public import SpectralRegularisation.Implementation.RootChargedChainEndpointWork

@[expose] public section

/-! Final suffix for an original matrix, eigenvalues, and the two computed
basis matrices. Its inputs may overlap the public output region. First
assemble the four output arrays contiguously above the protected frontier,
then copy the complete block to the Challenge output addresses. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFinalStoredOutput
open DeterministicSpectralRegularisation NLANaturalIndexCode

structure Layout where
  n : ℕ
  a : ℕ
  x : ℕ
  w : ℕ
  z : ℕ
  front : ℕ

def Layout.square (g : Layout) := 2*g.n*g.n
def Layout.vector (g : Layout) := 2*g.n
def Layout.zHigh (g : Layout) := g.front+g.square
def Layout.xHigh (g : Layout) := g.zHigh+g.vector
def Layout.wHigh (g : Layout) := g.xHigh+g.square
def Layout.diag (g : Layout) := g.wHigh+g.square
def Layout.xd (g : Layout) := g.diag+g.square
def Layout.reconstruction (g : Layout) := g.xd+g.square
def Layout.count (g : Layout) := 6*g.n*g.n+2*g.n
def Layout.input (s : MachineState) : Layout :=
  ⟨s.indices 0,s.indices 15,s.indices 16,s.indices 17,s.indices 18,s.indices 31⟩

structure Live (g : Layout) : Prop where
  a : g.a+g.square ≤ g.front
  x : g.x+g.square ≤ g.front
  w : g.w+g.square ≤ g.front
  z : g.z+g.vector ≤ g.front
  output : g.count ≤ g.front

structure Book (g : Layout) (s : MachineState) : Prop where
  order : s.indices 50000=g.n
  a : s.indices 50001=g.a
  x : s.indices 50002=g.x
  w : s.indices 50003=g.w
  z : s.indices 50004=g.z
  front : s.indices 50005=g.front
  square : s.indices 50006=g.square
  vector : s.indices 50007=g.vector
  zHigh : s.indices 50009=g.zHigh
  xHigh : s.indices 50010=g.xHigh
  wHigh : s.indices 50011=g.wHigh
  diag : s.indices 50012=g.diag
  xd : s.indices 50013=g.xd
  reconstruction : s.indices 50014=g.reconstruction
  count : s.indices 50015=g.count
  zero : s.indices 50050=0

theorem Book.transfer {g : Layout} {s f : MachineState} (b : Book g s)
    (h : ∀ i, 50000 ≤ i → f.indices i=s.indices i) : Book g f := by
  exact ⟨(h _ (by decide)).trans b.order,(h _ (by decide)).trans b.a,(h _ (by decide)).trans b.x,
    (h _ (by decide)).trans b.w,(h _ (by decide)).trans b.z,(h _ (by decide)).trans b.front,
    (h _ (by decide)).trans b.square,(h _ (by decide)).trans b.vector,(h _ (by decide)).trans b.zHigh,
    (h _ (by decide)).trans b.xHigh,(h _ (by decide)).trans b.wHigh,(h _ (by decide)).trans b.diag,
    (h _ (by decide)).trans b.xd,(h _ (by decide)).trans b.reconstruction,(h _ (by decide)).trans b.count,
    (h _ (by decide)).trans b.zero⟩

def setup : List Assignment := [
  .literal 50050 0,.literal 50051 2,.add 50000 0 50050,.add 50001 15 50050,.add 50002 16 50050,
  .add 50003 17 50050,.add 50004 18 50050,.add 50005 31 50050,.mul 50007 50051 50000,
  .mul 50006 50007 50000,.add 50009 50005 50006,.add 50010 50009 50007,.add 50011 50010 50006,
  .add 50012 50011 50006,.add 50013 50012 50006,.add 50014 50013 50006,.sub 50015 50012 50005]

theorem setup_book (s : MachineState) : Book (Layout.input s) (run setup s) := by
  let g:=Layout.input s
  let t:=run setup s
  have eqs:=NLANaturalIndexSSA.run_equations setup (by decide) s
  have zero : t.indices 50050=0 := eqs (.literal 50050 0) (by decide)
  have two : t.indices 50051=2 := eqs (.literal 50051 2) (by decide)
  have cp (dst src : ℕ) (he : Assignment.add dst src 50050 ∈ setup) (hs : src < 50000) :
      t.indices dst=s.indices src := by
    have e:=eqs _ he
    change t.indices dst=t.indices src+t.indices 50050 at e
    rw [zero,Nat.add_zero] at e
    refine e.trans (run_index_outside setup s src ?_)
    have low : ∀ a ∈ setup, 50000 ≤ destination a := by decide
    intro a ha;have:=low a ha;omega
  have n : t.indices 50000=g.n:=cp 50000 0 (by decide) (by decide)
  have f : t.indices 50005=g.front:=cp 50005 31 (by decide) (by decide)
  have vec : t.indices 50007=g.vector:=(eqs (.mul 50007 50051 50000) (by decide)).trans (congrArg₂ (·*·) two n)
  have sq : t.indices 50006=g.square:=(eqs (.mul 50006 50007 50000) (by decide)).trans (congrArg₂ (·*·) vec n)
  have add (d a b : ℕ) (he : Assignment.add d a b ∈ setup) : t.indices d=t.indices a+t.indices b:=eqs _ he
  have zh : t.indices 50009=g.zHigh:=(add 50009 50005 50006 (by decide)).trans (congrArg₂ (·+·) f sq)
  have xh : t.indices 50010=g.xHigh:=(add 50010 50009 50007 (by decide)).trans (congrArg₂ (·+·) zh vec)
  have wh : t.indices 50011=g.wHigh:=(add 50011 50010 50006 (by decide)).trans (congrArg₂ (·+·) xh sq)
  have dg : t.indices 50012=g.diag:=(add 50012 50011 50006 (by decide)).trans (congrArg₂ (·+·) wh sq)
  have xd : t.indices 50013=g.xd:=(add 50013 50012 50006 (by decide)).trans (congrArg₂ (·+·) dg sq)
  have recn : t.indices 50014=g.reconstruction:=(add 50014 50013 50006 (by decide)).trans (congrArg₂ (·+·) xd sq)
  have dif:=eqs (.sub 50015 50012 50005) (by decide)
  change t.indices 50015=t.indices 50012-t.indices 50005 at dif
  rw [dg,f] at dif
  have count : g.diag-g.front=g.count := by
    dsimp [Layout.diag,Layout.wHigh,Layout.xHigh,Layout.zHigh,Layout.count,Layout.vector,Layout.square]
    simp only [Nat.mul_assoc]
    omega
  exact ⟨n,cp 50001 15 (by decide) (by decide),cp 50002 16 (by decide) (by decide),cp 50003 17 (by decide) (by decide),
    cp 50004 18 (by decide) (by decide),f,sq,vec,zh,xh,wh,dg,xd,recn,dif.trans count,zero⟩

end NLARootFinalStoredOutput
end
