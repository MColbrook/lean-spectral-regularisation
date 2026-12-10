module

public import SpectralRegularisation.Implementation.UniformThinProductRootWork
public import SpectralRegularisation.Implementation.NodewiseMaterializeRootWork
public import SpectralRegularisation.Implementation.RectangularCropRootWork

@[expose] public section

noncomputable section
namespace NLAThinNodeMaterializeProgram
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

/-- Ordinary original factor/node/output bases. The original output may alias
factor arrays, but is explicitly separated from the two node arrays. -/
structure Data where
  n : ℕ
  w : ℕ
  u : ℕ
  v : ℕ
  a : ℕ
  b : ℕ
  output : ℕ

def freshBase (d : Data) : ℕ :=
  d.u+d.v+d.a+d.b+d.output+2*(d.n*d.w)+2*(d.n*d.w)+2*d.n+2*d.n+2*(d.n*d.n)

def allocationArguments : List Assignment := [
  .literal 2141 0,.literal 2142 2,
  .add 2140 2102 2103,.add 2140 2140 2104,.add 2140 2140 2105,.add 2140 2140 2106,
  .mul 2143 2100 2101,.mul 2143 2143 2142,
  .add 2140 2140 2143,.add 2140 2140 2143,
  .mul 2143 2100 2142,.add 2140 2140 2143,.add 2140 2140 2143,
  .mul 2143 2100 2100,.mul 2143 2143 2142,.add 2140 2140 2143]

def thinArguments : List Assignment := [
  .add 1600 2100 2141,.add 1601 2101 2141,.add 1602 2102 2141,
  .add 1603 2103 2141,.add 1604 2140 2141]

def nodeArguments : List Assignment := [
  .add 0 2100 2141,.add 20 2140 2141,.add 21 2104 2141,
  .add 22 2105 2141,.add 23 2106 2141]

def sources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program := [
  program allocationArguments,program thinArguments,NLAUniformThinProductProgram.thinProductProgram scheme,
  program nodeArguments,NLANodewiseMaterializeProgram.materializeProgram]

def materializeProgram {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  chainCode (sources scheme) 0 (programSize (sources scheme))++[.halt]

def materializeClock (q R : ℕ) (d : Data) : ℕ :=
  NLAUniformThinProductRoot.rootClock q R d.n d.w+NLANodewiseMaterializeRoot.rootClock d.n+31

structure Inputs (d : Data) (s : MachineState) : Prop where
  n_eq : s.indices 2100 = d.n
  w_eq : s.indices 2101 = d.w
  u_eq : s.indices 2102 = d.u
  v_eq : s.indices 2103 = d.v
  a_eq : s.indices 2104 = d.a
  b_eq : s.indices 2105 = d.b
  output_eq : s.indices 2106 = d.output

structure Caches (d : Data) (s : MachineState) : Prop extends Inputs d s where
  fresh_eq : s.indices 2140 = freshBase d
  zero : s.indices 2141 = 0

def NodesApart (d : Data) (memory : ℕ → ℝ) : Prop :=
  ∀ i < d.n, ∀ j < d.n,
    NLANodewiseQuotient.complexWord memory (d.a+2*i) ≠
      NLANodewiseQuotient.complexWord memory (d.b+2*j)

def OutputSeparated (d : Data) : Prop :=
  (d.output+2*d.n*d.n ≤ d.a ∨ d.a+2*d.n ≤ d.output) ∧
    (d.output+2*d.n*d.n ≤ d.b ∨ d.b+2*d.n ≤ d.output)

end NLAThinNodeMaterializeProgram
