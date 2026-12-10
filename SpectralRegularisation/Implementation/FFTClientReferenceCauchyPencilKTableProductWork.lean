module

/- Attributed higher-client port of ReferenceCauchyPencilKTableProductWork; original guarded
source SHA256 0d6ab33c0294b304307c6ffa54a4445a702f25160f8ba072147905cd6dee26d1. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilKTableDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilKTableProduct
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientReferenceCauchyPencilKTableProgram NLAFFTClientReferenceCauchyPencilKTableCalls
open NLAFFTClientReferenceCauchyPencilKTableData

structure ProductOutput (radix n k lambda K L R B : ℕ)
    (initial final : MachineState) : Prop where
  execution : execute (kTableProgram radix)
    (NLAFFTClientOrdinaryRectangularProductProgram.clock n k+8) initial=some final
  pc : final.pc=address radix 2
  cache : Cached n k lambda K L R B final
  frontier : final.indices 16=B+2*k*n
  entries : ∀row, row < k → ∀col, col < n →
    readComplex final.memory B (row*n+col)=
      NLAOrdinaryRectangularProductWords.entryValue initial.memory n k K L row col
  memory : ∀x, x < B ∨ B+2*k*n≤x → final.memory x=initial.memory x
  indices : ∀i,47700≤ i → final.indices i=initial.indices i
  reals : ∀i,8≤ i → final.registers i=initial.registers i

theorem product_prefix (radix n k lambda K L R B : ℕ) (s : MachineState)
    (hp : s.pc=0) (hn : s.indices 47600=n) (hk : s.indices 47601=k)
    (hlambda : s.indices 47602=lambda) (hK : s.indices 47603=K)
    (hL : s.indices 47604=L) (hR : s.indices 47605=R) (hB : s.indices 47606=B)
    (hKs : K+2*k*k≤B) (hLs : L+2*k*n≤B) :
    ∃final,ProductOutput radix n k lambda K L R B s final := by
  let args:=prepared radix 0 1 productAssignments s
  have hargs:=product_arguments radix n k lambda K L R B s hn hk hlambda hK hL hR hB
  have hSetup : execute (kTableProgram radix) 7 s=some args :=
    setup_execution radix 0 1 productAssignments (by decide) rfl s
      (by simpa [address] using hp)
  let start : MachineState:={args with pc:=0}
  obtain ⟨result,he,hh,hpc,h0,h1,h15,h16,h17,hw,hm,hi,hre⟩:=
    NLAFFTClientOrdinaryRectangularProductRoot.matrixProgram_correct n k K L B start rfl
      hargs.2.1 hargs.2.2.1 hargs.2.2.2.1 hargs.2.2.2.2.1 hargs.2.2.2.2.2 hKs hLs
  let final:=callResult radix 1 2 result
  have hCall : execute (kTableProgram radix)
      (NLAFFTClientOrdinaryRectangularProductProgram.clock n k+1) args=some final :=
    execute_call radix 1 2 NLAFFTClientOrdinaryRectangularProductProgram.matrixProgram
      (by decide) rfl args result (prepared_pc radix 0 1 productAssignments s)
      _ he hh
  refine ⟨final,?_,rfl,?_,h16,?_,?_,?_,?_⟩
  · rw [show NLAFFTClientOrdinaryRectangularProductProgram.clock n k+8=
        7+(NLAFFTClientOrdinaryRectangularProductProgram.clock n k+1) by omega,
      execute_add,hSetup,Option.bind_some]
    exact hCall
  · apply cached_high_transfer n k lambda K L R B args final hargs.1
    intro i hri
    exact hi i hri
  · intro row hr col hc
    change readComplex result.memory B (row*n+col)=_
    have h:=hw row hr col hc
    simpa only [start,args,prepared_memory] using h
  · intro x hx
    exact (hm x hx).trans (congrFun (prepared_memory radix 0 1 productAssignments s) x)
  · intro i hri
    exact (hi i (by omega)).trans
      (setting_high radix 0 1 productAssignments s (Or.inl rfl) i hri)
  · intro i hri
    exact (hre i hri).trans (congrFun (prepared_reals radix 0 1 productAssignments s) i)

end NLAFFTClientReferenceCauchyPencilKTableProduct
