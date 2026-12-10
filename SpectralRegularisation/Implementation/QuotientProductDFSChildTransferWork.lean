module

public import SpectralRegularisation.Implementation.QuotientProductDFSEffectsWork
public import SpectralRegularisation.Implementation.QuotientProductDFSChildEffectsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductDFSChildTransfer
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAQuotientProductDFSCached NLAQuotientProductDFSInvariant
open NLAQuotientProductDFSMemory NLAQuotientProductBFSShape
open NLAQuotientProductDFSChildEffects NLAQuotientFFTInvariant

theorem transfer_invariant (h arena S q : ℕ) (initial basis before after : MachineState)
    (hr : RunInvariant h arena S initial basis q before)
    (hn : NodeData h arena S after) (hc : after.indices 73106=q)
    (hp : ∀x,x<arena+28*2^h → after.memory x=before.memory x)
    (hm : ∀x,x<arena ∨ arena+512*2^h ≤ x → after.memory x=before.memory x)
    (hg : ∀i,73000 ≤ i → i<73100 → after.indices i=before.indices i)
    (hi : ∀i,74000 ≤ i → after.indices i=before.indices i)
    (hre : ∀i,32 ≤ i → after.registers i=before.registers i) :
    RunInvariant h arena S initial basis q after := by
 refine ⟨hn,hc,hr.counter_le,?_,?_,?_,?_,?_,?_⟩
 · intro x hx
   exact (hp x (by omega)).trans (hr.prefixFrame x hx)
 · intro row hrow
   have hql:=hr.counter_le
   have hrowL : row<transformLength h := by omega
   have hclass:=table_class_prefix (transformLength h) (coefficientDim h)
    (arena+20*2^h) row after.memory before.memory hrowL (by
      intro x hx
      apply hp x
      rw [transform_volume] at hx
      omega)
   exact hclass.trans (hr.values row hrow)
 · intro x hx
   exact (hm x hx).trans (hr.memoryFrame x hx)
 · intro i hil hir
   exact (hg i hil hir).trans (hr.globalFrame i hil hir)
 · intro i hii
   exact (hi i hii).trans (hr.indexFrame i hii)
 · intro i hii
   exact (hre i hii).trans (hr.realFrame i hii)

theorem header_update_low (h arena q : ℕ) (s child : MachineState)
    (hm : child.memory=Function.update s.memory (arena+44*2^h) (q:ℝ)) :
    ∀x,x<arena+28*2^h → child.memory x=s.memory x := by
 intro x hx
 rw [hm]
 apply Function.update_of_ne
 omega

theorem header_update_outside (h arena q : ℕ) (s child : MachineState)
    (hm : child.memory=Function.update s.memory (arena+44*2^h) (q:ℝ)) :
    ∀x,x<arena ∨ arena+512*2^h ≤ x → child.memory x=s.memory x := by
 intro x hx
 rw [hm]
 apply Function.update_of_ne
 have hn : 0<2^h := pow_pos (by decide) h
 omega

theorem bump_node (h arena S : ℕ) (s : MachineState) (pc : ℕ)
    (hn : NodeData h arena S s) :
    NodeData h arena S
      {s with
        pc := pc
        indices := Function.update s.indices 73106 (s.indices 73106+s.indices 73091)} := by
 apply node_transfer h arena S s _ hn
 intro i hi
 exact Function.update_of_ne (NLAQuotientProductDFSEffects.nodeKey_ne_counter i hi) _ _


theorem invariant_pc (h arena S q pc : ℕ) (initial basis s : MachineState)
    (hi : RunInvariant h arena S initial basis q s) :
    RunInvariant h arena S initial basis q {s with pc:=pc} := by
 refine ⟨node_transfer h arena S s _ hi.node (fun _ _=>rfl),
   hi.counter_eq,hi.counter_le,hi.prefixFrame,hi.values,hi.memoryFrame,
   hi.globalFrame,hi.indexFrame,hi.realFrame⟩

end NLAQuotientProductDFSChildTransfer
