module

public import SpectralRegularisation.Implementation.RootGeneralGeneratorComposeWork

@[expose] public section

/-! Live intervals for the transposed left generator and the final
ordinary left generator. Two extra n-word complex rows bound the
strided gather's last-column address. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralGenerator
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootGeneralAuxiliaryProduct
  NLARootGeneralAuxiliaryLayout NLAOrdinaryRectangularTransposeData

def blockT (g : Layout) := g.rightEnd+2*g.n
def lastT (g : Layout) := blockT g+2*g.n*g.r
def leftOutput (g : Layout) := lastT g+4*g.n
def outputEnd (g : Layout) := leftOutput g+2*g.n*(g.r+2)

def packCode : List Assignment :=
  [.add 128028 128027 128009,.add 128029 128028 128010,
   .add 128033 128029 128009,.add 128030 128033 128009,.add 128032 128001 128008,
   .mul 128034 128009 128032,.add 128031 128030 128034]

structure PackBook (g : Layout) (s : MachineState) : Prop extends ThinBook g s where
  blockT : bank s 28=NLARootGeneralGenerator.blockT g
  lastT : bank s 29=NLARootGeneralGenerator.lastT g
  leftOut : bank s 30=leftOutput g
  endPtr' : bank s 31=outputEnd g
  width : bank s 32=g.r+2

theorem PackBook.transfer {g : Layout} {s f : MachineState} (h : PackBook g s)
    (same : ∀ i, 128000 ≤ i → f.indices i=s.indices i) : PackBook g f := by
  have eqb (i : ℕ) : bank f i=bank s i:=same _ (by omega)
  exact ⟨h.toThinBook.transfer same,(eqb 28).trans h.blockT,(eqb 29).trans h.lastT,
    (eqb 30).trans h.leftOut,(eqb 31).trans h.endPtr',(eqb 32).trans h.width⟩

theorem pack_layout {g : Layout} {s : MachineState} (b : ThinBook g s) :
    PackBook g (run packCode s) := by
  let t:=run packCode s
  have eqb (i : ℕ) (hi : i < 28) : bank t i=bank s i := by
    apply run_index_outside
    intro a ha
    have bounds : ∀ e ∈ packCode, 128028 ≤ destination e := by decide
    have := bounds a ha
    omega
  have bk : ThinBook g t :=
    ⟨⟨(eqb 0 (by decide)).trans b.order,
      (eqb 1 (by decide)).trans b.rank,
      (eqb 2 (by decide)).trans b.lambda,
      (eqb 3 (by decide)).trans b.query,
      (eqb 4 (by decide)).trans b.qptr,
      (eqb 5 (by decide)).trans b.gen,
      (eqb 6 (by decide)).trans b.front,
      (eqb 7 (by decide)).trans b.one,
      (eqb 8 (by decide)).trans b.two,
      (eqb 9 (by decide)).trans b.vector,
      (eqb 10 (by decide)).trans b.rectangle,
      (eqb 11 (by decide)).trans b.square,
      (eqb 13 (by decide)).trans b.right,
      (eqb 14 (by decide)).trans b.ones,
      (eqb 15 (by decide)).trans b.negative,
      (eqb 16 (by decide)).trans b.identity,
      (eqb 17 (by decide)).trans b.spare,
      (eqb 18 (by decide)).trans b.cauchy,
      (eqb 19 (by decide)).trans b.coordinates,
      (eqb 20 (by decide)).trans b.auxiliary,
      (eqb 21 (by decide)).trans b.endPtr⟩,
     (eqb 22 (by decide)).trans b.leftSum,
     (eqb 23 (by decide)).trans b.leftBlock,
     (eqb 24 (by decide)).trans b.rightTop,
     (eqb 25 (by decide)).trans b.rightBlock,
     (eqb 26 (by decide)).trans b.rightBottom,
     (eqb 27 (by decide)).trans b.rightEnd⟩
  have eqs:=NLANaturalIndexSSA.run_equations packCode (by decide) s
  have add (d i j : ℕ) (hm : Assignment.add (128000+d) (128000+i) (128000+j) ∈ packCode) :
      bank t d=bank t i+bank t j := eqs _ hm
  have ht : bank t 28=blockT g := by rw [add 28 27 9 (by decide),bk.rightEnd,bk.vector];rfl
  have hl : bank t 29=lastT g := by rw [add 29 28 10 (by decide),ht,bk.rectangle];rfl
  have hi : bank t 33=lastT g+2*g.n := by rw [add 33 29 9 (by decide),hl,bk.vector]
  have ho : bank t 30=leftOutput g := by
    rw [add 30 33 9 (by decide),hi,bk.vector];dsimp [leftOutput];omega
  have hw : bank t 32=g.r+2 := by rw [add 32 1 8 (by decide),bk.rank,bk.two]
  have hw2 : bank t 34=2*g.n*(g.r+2) := by
    have e:=eqs (.mul 128034 128009 128032) (by decide)
    change bank t 34=bank t 9*bank t 32 at e
    rw [e,bk.vector,hw]
  have he : bank t 31=outputEnd g := by rw [add 31 30 34 (by decide),ho,hw2];rfl
  exact ⟨bk,ht,hl,ho,he,hw⟩

theorem transpose_spans (g : Layout) (hn : 1 ≤ g.n) :
    Separated g.n g.r g.leftBlock (blockT g) ∧
    Separated g.n 1 g.leftSum (lastT g) ∧ Separated (g.r+2) g.n g.rightEnd (leftOutput g) := by
  have hr : g.r ≤ g.n*g.r := by simpa using Nat.mul_le_mul_right g.r hn
  refine ⟨Or.inr ?_,Or.inr ?_,Or.inr ?_⟩ <;>
    dsimp [leftOutput,lastT,blockT,Layout.rightEnd,Layout.rightBottom,Layout.rightBlock,Layout.rightTop,Layout.leftBlock] <;>
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul] <;> nlinarith only [hn,hr]

end NLARootGeneralGenerator
end
