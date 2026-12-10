module

/- Attributed actual arbitrary-query cofactor consumer port of
ReferenceCauchyQueryTableRowsWork; original source SHA256
b9a911fa7b69741fecd6be3899bc7d55e9bbdba495976051b3ddae2f841f0811. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyQueryTableColumnLoopWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyQueryTableRows
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientReferenceCauchyQueryTableProgram NLAFFTClientReferenceCauchyQueryTableInvariant
open NLAFFTClientReferenceCauchyQueryTableTransitions NLAFFTClientReferenceCauchyQueryTableColumnLoop

theorem row_step (radix n k r queries row lambda left right B : ℕ) (hRadix : 32≤radix)
    (original s : MachineState) (hp : s.pc=address radix 5)
    (h : Invariant radix n k r queries lambda left right B (row*k) original s)
    (hRow : s.indices 43602=row) (hCol : s.indices 43603=0) (hr : row<k)
    (hLambda : lambda+2*n≤B) (hLeft : left+2*k*n≤B) (hRight : right+2*n*k≤B)
    (hQueries : queries+2*r≤B)
    (hAway : ∀ j,j<r → ∀ i,i<n → readComplex original.memory queries j≠readComplex original.memory lambda i) :
    ∃ ticks t,execute (tableProgram radix) ticks s=some t ∧ t.pc=address radix 5 ∧
      Invariant radix n k r queries lambda left right B ((row+1)*k) original t ∧
      t.indices 43602=row+1 ∧ t.indices 43603=0 ∧
      ticks≤k*(NLAFFTClientReferenceCauchyQueryScalarEntry.clock radix n r+3)+5 := by
  let a : MachineState:={s with pc:=address radix 6}
  have hEnter:=row_enter radix n k r queries lambda left right B row s hp h.cache hRow hr
  have hA : Invariant radix n k r queries lambda left right B (row*k+0) original a := by
    simpa only [Nat.add_zero] using pc_transfer radix n k r queries lambda left right B (row*k)
      (address radix 6) original s h
  obtain ⟨tc,b,he,hpcB,hb,hbr,hbc,htc⟩:=column_loop radix n k r queries row 0 lambda left right B
    hRadix original a rfl hA hRow hCol hr (Nat.zero_le k) hLambda hLeft hRight hQueries hAway
  obtain ⟨t,hRun,hpcT,hcache,htr,htc0,hm,hrg,hi,hf⟩:=
    row_advance radix n k r queries lambda left right B row b hpcB hb.cache hbr
  have ht : Invariant radix n k r queries lambda left right B ((row+1)*k) original t := by
    have hx:=state_transfer radix n k r queries lambda left right B (row*k+k) original b t hb hcache hm hf hi
      (fun i _=>congrFun hrg i)
    simpa only [Nat.add_mul,Nat.one_mul] using hx
  refine ⟨1+tc+3,t,?_,hpcT,ht,htr,htc0,?_⟩
  · rw [execute_add,execute_add,hEnter,Option.bind_some,he,Option.bind_some];exact hRun
  · simp only [Nat.sub_zero] at htc
    omega

end NLAFFTClientReferenceCauchyQueryTableRows
