module

public import SpectralRegularisation.Implementation.QuotientProductDFSEntryWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductDFSNodeGlue
open DeterministicSpectralRegularisation
open NLAQuotientProductDFSProgram NLAQuotientProductDFSCalls
open NLAQuotientProductDFSCached NLAQuotientProductDFSData

theorem entry_global_frame (h arena : ℕ) (s u : MachineState)
    (hp : s.pc=address 1) (hh : s.indices 73100=h) (ha : s.indices 73102=arena)
    (he : execute dfsProgram (NLAQuotientProductShapeRoot.shapeClock h+1) s=some u) :
    ∀i,73000 ≤ i → i<73100 → u.indices i=s.indices i := by
 obtain ⟨z,hez,hhz,hzpc,hr,hf⟩ :=
  NLAQuotientProductShapeRoot.shapeProgram_correct h arena {s with pc:=0} rfl hh ha
 have heCall:=execute_call 1 2 NLAQuotientProductShapeProgram.shapeProgram
  (by decide) rfl s z hp _ hez hhz
 rw [he] at heCall
 have heq : u=callResult 1 2 z:=Option.some.inj heCall
 rw [heq]
 intro i hil hir
 exact hf.indexFrame i (by
  simp only [NLAQuotientProductShapeCached.Protected]
  omega)

theorem nodeResult_rebase (h arena a b S : ℕ) (initial prepared final : MachineState)
    (hr : NodeResult h arena a b S prepared final)
    (hm : prepared.memory=initial.memory)
    (hg : ∀i,73000 ≤ i → i<73100 → prepared.indices i=initial.indices i)
    (hi : ∀i,74000 ≤ i → prepared.indices i=initial.indices i)
    (hre : ∀i,32 ≤ i → prepared.registers i=initial.registers i) :
    NodeResult h arena a b S initial final := by
 refine ⟨hr.node,?_,?_,?_,?_,?_⟩
 · intro i hii
   simpa only [hm] using hr.values i hii
 · intro x hx
   exact (hr.memoryFrame x hx).trans (congrFun hm x)
 · intro i hil hir
   exact (hr.globalFrame i hil hir).trans (hg i hil hir)
 · intro i hii
   exact (hr.indexFrame i hii).trans (hi i hii)
 · intro i hii
   exact (hr.realFrame i hii).trans (hre i hii)

end NLAQuotientProductDFSNodeGlue
