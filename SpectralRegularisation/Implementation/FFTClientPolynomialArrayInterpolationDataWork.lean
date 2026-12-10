module

/- Attributed source port of PolynomialArrayInterpolationDataWork; original pinned source SHA256 9b13af9be608823af19722848a9173fb6a6e49a90bb91ea4f1e15a0c25b8a7b6. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialArrayInterpolationProgramWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialArrayInterpolationData
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientPolynomialArrayInterpolationProgram

def valuesEnd (base E L : ℕ) : ℕ := base+2*L*E
def temporaryValues (output E L : ℕ) : ℕ := valuesEnd output E L+2*E
def nodeBase (output E L : ℕ) : ℕ := temporaryValues output E L+2*L
def arena (output E L : ℕ) : ℕ := nodeBase output E L+2*L
def endAddress (k output E L : ℕ) : ℕ :=
  NLAFFTClientPolynomialInterpolationLayout.endAddress k L (arena output E L)
def rowValues (memory : ℕ → ℝ) (source E row point : ℕ) : ℂ :=
  NLAPolynomialDegree.readComplex memory source (point*E+row)
def rowInterpolant (memory : ℕ → ℝ) (source E L row : ℕ) : Polynomial ℂ :=
  NLAPolynomialInterpolationAlgebra.interpolant L (fun i => (i:ℂ)) (rowValues memory source E row)

structure Cached (E L source output row : ℕ) (s : MachineState) : Prop where
  entries : s.indices 9700=E
  points : s.indices 9701=L
  temporaryValues : s.indices 9704=NLAFFTClientPolynomialArrayInterpolationData.temporaryValues output E L
  nodes : s.indices 9705=nodeBase output E L
  arena : s.indices 9706=NLAFFTClientPolynomialArrayInterpolationData.arena output E L
  counter : s.indices 9707=row
  sourceCursor : s.indices 9708=source+2*row
  outputCursor : s.indices 9709=output+2*L*row
  zero : s.indices 9710=0
  one : s.indices 9711=1
  two : s.indices 9712=2
  stride : s.indices 9713=2*L

theorem setup_safe : NLANaturalIndexSSA.Safe setupAssignments := by decide

theorem setup_cached (E L source output : ℕ) (s : MachineState)
    (hE : s.indices 0=E) (hL : s.indices 1=L)
    (hSource : s.indices 15=source) (hOutput : s.indices 16=output) :
    Cached E L source output 0 (run setupAssignments s) := by
  let t := run setupAssignments s
  have eqn := NLANaturalIndexSSA.run_equations setupAssignments setup_safe s
  have addEq (d l r : ℕ) (h : Assignment.add d l r ∈ setupAssignments) :
      t.indices d=t.indices l+t.indices r := eqn (.add d l r) h
  have mulEq (d l r : ℕ) (h : Assignment.mul d l r ∈ setupAssignments) :
      t.indices d=t.indices l*t.indices r := eqn (.mul d l r) h
  have keep (i : ℕ) (hi : i<9700) : t.indices i=s.indices i := by
    apply run_index_outside
    simp only [setupAssignments,List.mem_cons,List.not_mem_nil,or_false]
    intro e he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [destination] <;> omega
  have h0 : t.indices 9710=0 := eqn (.literal 9710 0) (by simp [setupAssignments])
  have h1 : t.indices 9711=1 := eqn (.literal 9711 1) (by simp [setupAssignments])
  have h2 : t.indices 9712=2 := eqn (.literal 9712 2) (by simp [setupAssignments])
  have hE' : t.indices 9700=E := by
    simpa only [keep 0 (by omega),hE,h0,Nat.add_zero] using addEq 9700 0 9710 (by simp [setupAssignments])
  have hL' : t.indices 9701=L := by
    simpa only [keep 1 (by omega),hL,h0,Nat.add_zero] using addEq 9701 1 9710 (by simp [setupAssignments])
  have hS : t.indices 9702=source := by
    simpa only [keep 15 (by omega),hSource,h0,Nat.add_zero] using addEq 9702 15 9710 (by simp [setupAssignments])
  have hO : t.indices 9703=output := by
    simpa only [keep 16 (by omega),hOutput,h0,Nat.add_zero] using addEq 9703 16 9710 (by simp [setupAssignments])
  have hStride : t.indices 9713=2*L := by
    simpa only [h2,hL'] using mulEq 9713 9712 9701 (by simp [setupAssignments])
  have hTotal : t.indices 9714=2*L*E := by
    simpa only [hStride,hE'] using mulEq 9714 9713 9700 (by simp [setupAssignments])
  have hGap : t.indices 9715=2*E := by
    simpa only [h2,hE'] using mulEq 9715 9712 9700 (by simp [setupAssignments])
  have hEnd : t.indices 9716=output+2*L*E := by
    simpa only [hO,hTotal] using addEq 9716 9703 9714 (by simp [setupAssignments])
  have hTmp : t.indices 9704=temporaryValues output E L := by
    simpa only [hEnd,hGap,temporaryValues,valuesEnd] using addEq 9704 9716 9715 (by simp [setupAssignments])
  have hNode : t.indices 9705=nodeBase output E L := by
    simpa only [hTmp,hStride,nodeBase] using addEq 9705 9704 9713 (by simp [setupAssignments])
  have hArena : t.indices 9706=arena output E L := by
    simpa only [hNode,hStride,arena] using addEq 9706 9705 9713 (by simp [setupAssignments])
  refine ⟨hE',hL',hTmp,hNode,hArena,?_,?_,?_,h0,h1,h2,hStride⟩
  · exact eqn (.literal 9707 0) (by simp [setupAssignments])
  · simpa only [hS,h0,Nat.add_zero,Nat.mul_zero] using addEq 9708 9702 9710 (by simp [setupAssignments])
  · simpa only [hO,h0,Nat.add_zero,Nat.mul_zero] using addEq 9709 9703 9710 (by simp [setupAssignments])

theorem cached_transfer (E L source output row : ℕ) (s t : MachineState)
    (hc : Cached E L source output row s)
    (hi : ∀ i, 9700 ≤ i → t.indices i=s.indices i) : Cached E L source output row t := by
  rcases hc with ⟨hE,hL,hTmp,hNode,hArena,hRow,hSource,hOutput,h0,h1,h2,hStride⟩
  constructor <;> first | exact (hi _ (by omega)).trans (by assumption)

theorem row_gather_separate (E L source output row : ℕ) (hr : row<E)
    (hBefore : valuesEnd source E L ≤ output) :
    source+2*row+2*E*L ≤ temporaryValues output E L := by
  dsimp only [valuesEnd] at hBefore
  dsimp only [temporaryValues,valuesEnd]
  nlinarith

theorem gathered_row_word (memory : ℕ → ℝ) (source E row point : ℕ) :
    NLAToomStridedGather.complexWord memory (source+2*row) (E*point)=
      rowValues memory source E row point := by
  have h : source+2*row+2*(E*point)=source+2*(point*E+row) := by ring
  simp only [NLAToomStridedGather.complexWord,rowValues,NLAPolynomialDegree.readComplex,h]

theorem output_row_before_temporary (E L output row : ℕ) (hr : row<E) :
    output+2*L*row+2*L ≤ temporaryValues output E L := by
  have h := Nat.mul_le_mul_left (2*L) (show row+1 ≤ E by omega)
  dsimp only [temporaryValues,valuesEnd]
  nlinarith

end NLAFFTClientPolynomialArrayInterpolationData
