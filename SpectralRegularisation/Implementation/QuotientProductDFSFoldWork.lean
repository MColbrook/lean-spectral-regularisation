module

public import SpectralRegularisation.Implementation.QuotientProductDFSDataWork
public import SpectralRegularisation.Implementation.QuotientPolynomialFoldSemanticWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductDFSFold
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAQuotientProductDFSProgram NLAQuotientProductDFSCalls NLAQuotientProductDFSCached
open NLAQuotientProductBFSShape NLAQuotientFFTCoefficientCodec
open NLAQuotientPolynomialPackingInvariant

theorem fold_child (h arena S q : ℕ) (s : MachineState) (hp : s.pc=address 35)
    (hn : NodeData h arena S s) (hq : q<transformLength h) (hcounter : s.indices 73106=q)
    (hL : s.indices 67000=1) (hD : s.indices 67001=coefficientDim h)
    (hs : s.indices 67002=arena+256*2^h)
    (ho : s.indices 67003=arena+20*2^h+2*q*coefficientDim h) :
    ∃ticks final,execute dfsProgram ticks s=some final ∧ final.pc=address 36 ∧
      NodeData h arena S final ∧ final.indices 73106=q ∧
      NLAQuotientPolynomialFoldRoot.Result 1 (coefficientDim h) (arena+256*2^h)
        (arena+20*2^h+2*q*coefficientDim h) s final ∧
      ticks ≤ 18*coefficientDim h+42 := by
 have hrow : arena+20*2^h+2*q*coefficientDim h+2*coefficientDim h ≤ arena+256*2^h := by
  have hx:=NLAQuotientProductDFSLayout.product_row_before_child h arena q hq
  simpa only [NLAQuotientProductDFSLayout.productsBase,NLAQuotientProductDFSLayout.childArena,
    Nat.mul_assoc] using hx
 obtain ⟨ticks,z,he,hh,_hzpc,hr,ht⟩:=
  NLAQuotientPolynomialFoldRoot.foldProgram_correct 1 (coefficientDim h) (arena+256*2^h)
   (arena+20*2^h+2*q*coefficientDim h) {s with pc:=0} rfl hL hD hs ho
    (Or.inr (by simpa only [Nat.mul_one] using hrow))
 let final:=callResult 35 36 z
 have heFinal:=execute_call 35 36 NLAQuotientPolynomialFoldProgram.foldProgram
  (by decide) rfl s z hp ticks he hh
 have hfinal : NLAQuotientPolynomialFoldRoot.Result 1 (coefficientDim h) (arena+256*2^h)
      (arena+20*2^h+2*q*coefficientDim h) s final :=
 by
  constructor
  · simpa only [final,callResult_indices] using hr.metadata
  · simpa only [final,callResult_memory] using hr.values
  · simpa only [final,callResult_memory] using hr.memoryFrame
  · simpa only [final,callResult_indices] using hr.indexFrame
  · simpa only [final,callResult_reals] using hr.realFrame
 refine ⟨ticks+1,final,heFinal,rfl,?_,?_,hfinal,?_⟩
 · exact node_transfer h arena S s final hn (fun i hi=>hfinal.indexFrame i (by
    have :=nodeKey_high i hi;omega))
 · exact (hfinal.indexFrame _ (by omega)).trans hcounter
 · have hx : ticks ≤ 18*coefficientDim h+41 := by
    simpa only [NLAQuotientPolynomialFoldLoop.foldClock,Nat.one_mul] using ht
   omega

theorem folded_child_class (h arena q source : ℕ) (initial final : MachineState)
    (hr : NLAQuotientPolynomialFoldRoot.Result 1 (coefficientDim h) source
      (arena+20*2^h+2*q*coefficientDim h) initial final) (A B : ℕ→ℂ)
    (hProducts : ∀i,i<2*coefficientDim h → readComplex initial.memory source i=
      (prefixPolynomial (coefficientDim h) A*prefixPolynomial (coefficientDim h) B).coeff i) :
    encoded (coefficientDim h)
      (fun i=>readComplex final.memory (arena+20*2^h) (q*coefficientDim h+i))=
      encoded (coefficientDim h) A*encoded (coefficientDim h) B := by
 have hx:=NLAQuotientPolynomialFoldSemantic.folded_class 1 (coefficientDim h) source
  (arena+20*2^h+2*q*coefficientDim h) initial final hr (fun _=>A) (fun _=>B)
   (by
    intro r hri i hii
    have heq : r=0:=by omega
    subst r
    simpa only [Nat.zero_mul,Nat.zero_add] using hProducts i hii) 0 (by omega)
 have heq : arena+20*2^h+2*q*coefficientDim h=
     arena+20*2^h+2*(q*coefficientDim h) := by ring
 rw [heq] at hx
 simpa only [Nat.zero_mul,Nat.zero_add,readComplex_rebase] using hx

end NLAQuotientProductDFSFold
