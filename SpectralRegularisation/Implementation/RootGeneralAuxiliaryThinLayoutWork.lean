module

public import SpectralRegularisation.Implementation.RootGeneralAuxiliaryWordsWork
public import SpectralRegularisation.Implementation.RootGeneralAuxiliaryCallWork

@[expose] public section

/-! Allocate the thin auxiliary products immediately after the transformed
matrix. The top row and middle block of the right generator are deliberately
adjacent in row-major order. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralAuxiliaryLayout
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootGeneralAuxiliaryProduct

def Layout.leftSum (g : Layout) := g.endPtr+2*g.n
def Layout.leftBlock (g : Layout) := g.leftSum+2*g.n
def Layout.rightTop (g : Layout) := g.leftBlock+2*g.n*g.r
def Layout.rightBlock (g : Layout) := g.rightTop+2*g.n
def Layout.rightBottom (g : Layout) := g.rightBlock+2*g.n*g.r
def Layout.rightEnd (g : Layout) := g.rightBottom+2*g.n

def thinCode : List Assignment := [
  .add 128022 128021 128009,.add 128023 128022 128009,.add 128024 128023 128010,
  .add 128025 128024 128009,.add 128026 128025 128010,.add 128027 128026 128009]

structure ThinBook (g : Layout) (s : MachineState) : Prop extends Book g s where
  leftSum : bank s 22=g.leftSum
  leftBlock : bank s 23=g.leftBlock
  rightTop : bank s 24=g.rightTop
  rightBlock : bank s 25=g.rightBlock
  rightBottom : bank s 26=g.rightBottom
  rightEnd : bank s 27=g.rightEnd

theorem ThinBook.transfer {g : Layout} {s f : MachineState} (h : ThinBook g s)
    (same : ∀ i, 128000 ≤ i → f.indices i=s.indices i) : ThinBook g f := by
  have eqb (i : ℕ) : bank f i=bank s i:=same _ (by omega)
  exact ⟨h.toBook.transfer same,(eqb 22).trans h.leftSum,(eqb 23).trans h.leftBlock,
    (eqb 24).trans h.rightTop,(eqb 25).trans h.rightBlock,(eqb 26).trans h.rightBottom,(eqb 27).trans h.rightEnd⟩

theorem thin_args_ready {g : Layout} (s : MachineState) (h : Book g s) : ThinBook g (run thinCode s) := by
  let t:=run thinCode s
  have same (i : ℕ) (hi : i < 128022 ∨ 128028 ≤ i) : t.indices i=s.indices i := by
    apply run_index_outside
    intro e he
    have bounds : ∀ a ∈ thinCode, 128022 ≤ destination a ∧ destination a ≤ 128027 := by decide
    have := bounds e he
    omega
  have eqb (i : ℕ) (hi : i < 22) : bank t i=bank s i:=same _ (Or.inl (by omega))
  have b : Book g t :=
    ⟨(eqb 0 (by decide)).trans h.order,
     (eqb 1 (by decide)).trans h.rank,
     (eqb 2 (by decide)).trans h.lambda,
     (eqb 3 (by decide)).trans h.query,
     (eqb 4 (by decide)).trans h.qptr,
     (eqb 5 (by decide)).trans h.gen,
     (eqb 6 (by decide)).trans h.front,
     (eqb 7 (by decide)).trans h.one,
     (eqb 8 (by decide)).trans h.two,
     (eqb 9 (by decide)).trans h.vector,
     (eqb 10 (by decide)).trans h.rectangle,
     (eqb 11 (by decide)).trans h.square,
     (eqb 13 (by decide)).trans h.right,
     (eqb 14 (by decide)).trans h.ones,
     (eqb 15 (by decide)).trans h.negative,
     (eqb 16 (by decide)).trans h.identity,
     (eqb 17 (by decide)).trans h.spare,
     (eqb 18 (by decide)).trans h.cauchy,
     (eqb 19 (by decide)).trans h.coordinates,
     (eqb 20 (by decide)).trans h.auxiliary,
     (eqb 21 (by decide)).trans h.endPtr⟩
  have eqs:=NLANaturalIndexSSA.run_equations thinCode (by decide) s
  have add (d i j : ℕ) (hm : Assignment.add (128000+d) (128000+i) (128000+j) ∈ thinCode) :
      bank t d=bank t i+bank t j:=eqs _ hm
  have a22 : bank t 22=g.leftSum := by rw [add 22 21 9 (by decide),b.endPtr,b.vector];rfl
  have a23 : bank t 23=g.leftBlock := by rw [add 23 22 9 (by decide),a22,b.vector];rfl
  have a24 : bank t 24=g.rightTop := by rw [add 24 23 10 (by decide),a23,b.rectangle];rfl
  have a25 : bank t 25=g.rightBlock := by rw [add 25 24 9 (by decide),a24,b.vector];rfl
  have a26 : bank t 26=g.rightBottom := by rw [add 26 25 10 (by decide),a25,b.rectangle];rfl
  have a27 : bank t 27=g.rightEnd := by rw [add 27 26 9 (by decide),a26,b.vector];rfl
  exact ⟨b,a22,a23,a24,a25,a26,a27⟩

def yOnesPorts : Ports := ⟨0,1,7,2,3,15,5,14,21,22⟩
def lOnesPorts : Ports := ⟨0,7,7,6,2,14,14,21,22,23⟩
def lBlockPorts : Ports := ⟨0,7,1,6,2,14,14,15,23,24⟩

theorem thin_spans {g : Layout} (h : Live g) :
    NLACauchyDenseDomain.SourcesBefore g.n g.r 1 g.lambda g.query g.negative g.gen g.ones g.endPtr g.leftSum ∧
    NLACauchyDenseDomain.SourcesBefore g.n 1 1 g.front g.lambda g.ones g.ones g.endPtr g.leftSum g.leftBlock ∧
    NLACauchyDenseDomain.SourcesBefore g.n 1 g.r g.front g.lambda g.ones g.ones g.negative g.leftBlock g.rightTop := by
  rcases h with ⟨hl,hz,hq,hg⟩
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_⟩⟩ <;>
    simp only [Layout.rightTop,Layout.leftBlock,Layout.leftSum,Layout.endPtr,Layout.auxiliary,
      Layout.coordinates,Layout.cauchy,Layout.spare,Layout.identity,Layout.negative,
      Layout.ones,Layout.right,Nat.mul_one] <;> omega

end NLARootGeneralAuxiliaryLayout
end
