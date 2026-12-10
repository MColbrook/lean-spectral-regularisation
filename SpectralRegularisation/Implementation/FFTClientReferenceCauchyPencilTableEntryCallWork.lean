module

/- Attributed higher-client port of ReferenceCauchyPencilTableEntryCallWork; original
guarded source SHA256 4a2144efedc4d29882fea3d1f299e1acbc22384eaf533e04f6a2ae897419f2c6.
Actual polynomial execution is retargeted to the proved quotient-FFT backend and fixed
radix32 layout; all runtime dimensions, input norms, source bounds and output/frame meanings
are preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilTableControlWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilTableEntryCall
open DeterministicSpectralRegularisation NLAFFTClientReferenceCauchyPencilTableProgram
open NLAFFTClientReferenceCauchyPencilTableCalls NLAFFTClientReferenceCauchyPencilTableData

theorem cached_of_entry (radix n k row column lambda left right B ticks : ℕ)
    (initial raw : MachineState) (h : Cached n k lambda left right B initial)
    (o : NLAFFTClientReferenceCauchyPencilScalarEntry.RootOutput radix n k row column lambda left right B ticks
      {initial with pc:=0} raw) :
    Cached n k lambda left right B (callResult radix 7 8 raw) := by
  let g:=o.geometry
  exact ⟨g.nArg,g.kArg,g.lambdaArg,g.leftArg,g.rightArg,g.baseArg,g.samplesArg,
    g.gatherLeftArg,g.gatherRightArg,g.scratchArg,g.squareArg,g.p0Arg,g.evaluationArg,
    g.zero,g.one,g.two,(o.indices 43800 (by decide)).trans h.loopOne,
    (o.indices 43801 (by decide)).trans h.loopZero⟩

theorem entry_call (radix n k row column lambda left right B : ℕ) (hRadix : 32≤radix)
    (initial : MachineState) (hp : initial.pc=address radix 7)
    (h : Cached n k lambda left right B initial)
    (hRowArg : initial.indices 43602=row) (hColArg : initial.indices 43603=column)
    (hRow : row<k) (hCol : column<k)
    (hLambda : lambda+2*n≤B) (hLeft : left+2*k*n≤B) (hRight : right+2*n*k≤B)
    (hNorm : ∀ i,i<n → ‖NLAPolynomialDegree.readComplex initial.memory lambda i‖≤2) :
    ∃ ticks raw,
      NLAFFTClientReferenceCauchyPencilScalarEntry.RootOutput radix n k row column lambda left right B ticks
        {initial with pc:=0} raw ∧
      execute (tableProgram radix) (ticks+1) initial=some (callResult radix 7 8 raw) ∧
      Cached n k lambda left right B (callResult radix 7 8 raw) := by
  obtain ⟨ticks,raw,o⟩:=NLAFFTClientReferenceCauchyPencilScalarEntry.scalarEntryProgram_correct
    radix n k row column lambda left right B hRadix {initial with pc:=0} rfl
    h.nArg h.kArg hRowArg hColArg h.lambdaArg h.leftArg h.rightArg h.baseArg
    hRow hCol hLambda hLeft hRight hNorm
  exact ⟨ticks,raw,o,execute_call radix 7 8 _ (by decide) rfl initial raw hp ticks o.execution o.halted,
    cached_of_entry radix n k row column lambda left right B ticks initial raw h o⟩

end NLAFFTClientReferenceCauchyPencilTableEntryCall
