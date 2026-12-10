module

public import SpectralRegularisation.Implementation.QuotientProductDFSCachedWork
public import SpectralRegularisation.Implementation.QuotientProductBaseDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductDFSData
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAQuotientProductDFSCached

def nodeProduct (h a b : ℕ) (memory : ℕ → ℝ) : Polynomial ℂ :=
 NLAQuotientProductBaseData.inputProduct (2^h) a b memory

structure NodeResult (h arena a b S : ℕ) (initial final : MachineState) : Prop where
 node : NodeData h arena S final
 values : ∀i,i<2*2^h → readComplex final.memory arena i=(nodeProduct h a b initial.memory).coeff i
 memoryFrame : ∀x,x<arena ∨ arena+512*2^h ≤ x → final.memory x=initial.memory x
 globalFrame : ∀i,73000 ≤ i → i<73100 → final.indices i=initial.indices i
 indexFrame : ∀i,74000 ≤ i → final.indices i=initial.indices i
 realFrame : ∀i,32 ≤ i → final.registers i=initial.registers i

theorem nodeResult_transfer (h arena a b S : ℕ) (initial s u : MachineState)
    (hr : NodeResult h arena a b S initial s) (hm : u.memory=s.memory)
    (hi : ∀i,73000 ≤ i → u.indices i=s.indices i)
    (hre : ∀i,32 ≤ i → u.registers i=s.registers i) : NodeResult h arena a b S initial u := by
 refine ⟨node_transfer h arena S s u hr.node (fun i hk=>hi i (by
   have := nodeKey_high i hk;omega)),?_,?_,?_,?_,?_⟩
 · intro i hii
   rw [hm];exact hr.values i hii
 · intro x hx
   exact (congrFun hm x).trans (hr.memoryFrame x hx)
 · intro i hil hir
   exact (hi i hil).trans (hr.globalFrame i hil hir)
 · intro i hii
   exact (hi i (by omega)).trans (hr.indexFrame i hii)
 · intro i hii
   exact (hre i hii).trans (hr.realFrame i hii)

end NLAQuotientProductDFSData
