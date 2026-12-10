module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventQueryProductProductWork; original source SHA256
c2ab57f03dc3b5a7e95f2623dad0526c4689eaecbc0a18b9f08cfef59e3ae6a2. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventQueryProductDataWork
public import SpectralRegularisation.Implementation.GeneralRectangularProductRootWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventQueryProductProduct
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientResolventQueryProductProgram NLAFFTClientResolventQueryProductCalls
open NLAFFTClientResolventQueryProductData

def productClock (onLeft : Bool) (n k p : ℕ) : ℕ :=
  NLAGeneralRectangularProductProgram.clock (productRows onLeft n k)
    (productCols onLeft n k) p

structure ProductOutput (onLeft : Bool)
    (radix n k p count queries lambda K L R B : ℕ)
    (initial final : MachineState) : Prop where
  execution : execute (productTableProgram onLeft radix)
    (productClock onLeft n k p+9) initial=some final
  pc : final.pc=address onLeft radix 2
  cache : Cached n k p count queries lambda K L R B final
  frontier : final.indices 16=B+2*k*n
  entries : ∀row,row<productRows onLeft n k → ∀col,col<productCols onLeft n k →
    readComplex final.memory B (row*productCols onLeft n k+col)=
      NLAGeneralRectangularProductWords.entryValue initial.memory
        (productCols onLeft n k) p K L row col
  memory : ∀x,x<B ∨ B+2*k*n≤ x → final.memory x=initial.memory x
  indices : ∀i,47700≤ i → final.indices i=initial.indices i
  reals : ∀i,8≤ i → final.registers i=initial.registers i

theorem product_prefix (onLeft : Bool)
    (radix n k p count queries lambda K L R B : ℕ)
    (s : MachineState) (hp : s.pc=0)
    (hn : s.indices 47600=n) (hk : s.indices 47601=k)
    (hlambda : s.indices 47602=lambda) (hK : s.indices 47603=K)
    (hL : s.indices 47604=L) (hR : s.indices 47605=R) (hB : s.indices 47606=B)
    (hinner : s.indices 47608=p) (hcount : s.indices 47609=count)
    (hqueries : s.indices 47610=queries)
    (hKs : K+2*productRows onLeft n k*p≤ B)
    (hLs : L+2*p*productCols onLeft n k≤ B) :
    ∃final,ProductOutput onLeft radix n k p count queries lambda K L R B s final := by
  let args:=prepared onLeft radix 0 1 (productAssignments onLeft) s
  have hargs:=product_arguments onLeft radix n k p count queries lambda K L R B s
    hn hk hlambda hK hL hR hB hinner hcount hqueries
  have hSetup : execute (productTableProgram onLeft radix) 8 s=some args :=
    setup_execution onLeft radix 0 1 (productAssignments onLeft) (by decide) rfl s
      (by simpa [address] using hp)
  let start : MachineState:={args with pc:=0}
  obtain ⟨result,he,hh,hpc,h0,h1,h15,h16,h17,hw,hm,hi,hre⟩:=
    NLAGeneralRectangularProductRoot.matrixProgram_correct (productRows onLeft n k)
      (productCols onLeft n k) p K L B start rfl
      hargs.2.1 hargs.2.2.1 hargs.2.2.2.1 hargs.2.2.2.2.1
      hargs.2.2.2.2.2.1 hargs.2.2.2.2.2.2 hKs hLs
  let final:=callResult onLeft radix 1 2 result
  have hCall : execute (productTableProgram onLeft radix)
      (productClock onLeft n k p+1) args=some final :=
    execute_call onLeft radix 1 2 NLAGeneralRectangularProductProgram.matrixProgram
      (by decide) rfl args result
      (prepared_pc onLeft radix 0 1 (productAssignments onLeft) s) _ he hh
  have hspan : 2*productRows onLeft n k*productCols onLeft n k=2*k*n := by
    simpa only [Nat.mul_assoc] using congrArg (fun t:ℕ=>2*t) (product_size onLeft n k)
  refine ⟨final,?_,rfl,?_,?_,?_,?_,?_,?_⟩
  · rw [show productClock onLeft n k p+9=8+(productClock onLeft n k p+1) by omega,
      execute_add,hSetup,Option.bind_some]
    exact hCall
  · apply cached_high_transfer n k p count queries lambda K L R B args final hargs.1
    intro i hri
    exact hi i hri
  · change result.indices 16=B+2*k*n
    simpa only [hspan] using h16
  · intro row hr col hc
    change readComplex result.memory B (row*productCols onLeft n k+col)=_
    have h:=hw row hr col hc
    simpa only [start,args,prepared_memory] using h
  · intro x hx
    have hx' : x<B ∨ B+2*productRows onLeft n k*productCols onLeft n k≤ x := by
      simpa only [hspan] using hx
    exact (hm x hx').trans
      (congrFun (prepared_memory onLeft radix 0 1 (productAssignments onLeft) s) x)
  · intro i hri
    exact (hi i (by omega)).trans
      (setting_high onLeft radix 0 1 (productAssignments onLeft) s (Or.inl rfl) i hri)
  · intro i hri
    exact (hre i hri).trans
      (congrFun (prepared_reals onLeft radix 0 1 (productAssignments onLeft) s) i)

end NLAFFTClientResolventQueryProductProduct
