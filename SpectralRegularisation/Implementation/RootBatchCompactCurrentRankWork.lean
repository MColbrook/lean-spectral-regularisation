module

public import SpectralRegularisation.Implementation.RootBatchCompactRankPublishedArraysWork
public import SpectralRegularisation.Implementation.RootBatchCompactRankInputBoundsWork
public import SpectralRegularisation.Implementation.RootBatchCompactRankHeadSemanticsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.RankStorage
open Matrix DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors NLARootBatch.ExactHead NLARootBatch.Pairing NLARootBatch.Gather NLAResolventVectorAccuracy
theorem compact_current_rank {n r l d F G : ℕ}{levels : Fin n→ℕ}{R : Bool→CMatrix n}
    {D : SourceData n r l}{z : Fin n→ℂ}{pick : Selected D z}
    (a : MachineState)(pc : a.pc=0)(call : CallSource D z a)(head : HeadMemory D z pick levels R d F G a)
    (pairSpan : a.indices 140017+2*n≤a.indices 187480)(headR : a.indices 187480+n≤a.indices 187481)
    (headL : a.indices 187481+n≤a.indices 31)
    (refFront : F≤a.indices 113707)(numFront : G≤a.indices 113707)
    (rb : ∀ side,a.indices (trianglePort side)+2*(n*n)≤a.indices 113707)
    (heads : Bool→Fin n→ℝ)
    (pair : ∀ i : Fin n, NLAPolynomialDegree.readComplex a.memory (a.indices 140017) i.val=sourcePairing D (z i) (pick.rc i) (pick.lr i))
    (headValues : ∀ side (i : Fin n), a.memory (a.indices (leasedSlot side)+i.val)=heads side i) :
    ∃ t f, execute compactRank t a=some f ∧ Halted compactRank f ∧ t≤12*compactWords n r l+168 ∧
      CompactRecord n r l a f ∧ CallSource D z f ∧ HeadMemory D z pick levels R d F G f ∧
      f.indices 140017+2*n≤f.indices 31 ∧ (∀side,f.indices (leasedSlot side)+n≤f.indices 31) ∧
      (∀ i : Fin n, NLAPolynomialDegree.readComplex f.memory (f.indices 140017) i.val=sourcePairing D (z i) (pick.rc i) (pick.lr i)) ∧
      ∀ side (i : Fin n), f.memory (f.indices (leasedSlot side)+i.val)=heads side i := by
  obtain ⟨t,f,exec,halt,paid,rec⟩:=compact_rank a pc head.dim head.raw.rightWidth head.raw.leftWidth call.queries
    (live_rank_fields call head pairSpan headR headL)
  have tx:=rec.transfer
  have preserve : ∀ i∈[180000,187200,185150,181210,181211,181212,181213,114003,114352,120002,120003,120004,
      178111,178241,187201,187202], f.indices i=a.indices i := by
    intro i hi
    have H : ∀ k∈[180000,187200,185150,181210,181211,181212,181213,114003,114352,120002,120003,120004,
        178111,178241,187201,187202],20≤k ∧ k≠31 ∧ k∉scratchPorts ∧ k∉compactFields.map Prod.fst := by decide +kernel
    obtain ⟨i0,i1,i2,i3⟩:=H i hi
    exact rec.ports i i0 i1 i2 i3
  have args:=tx.call call (by intro i hi;apply preserve;simp only [List.mem_cons,List.not_mem_nil,or_false] at hi ⊢;omega)
  have B : a.indices 113707≤f.indices 31 := by rw [rec.frontier];omega
  have h:=tx.head_memory head refFront numFront B rb (fun j hj=>rec.before j (by omega)) (by
    intro i hi;apply preserve;simp only [List.mem_cons,List.not_mem_nil,or_false] at hi ⊢;omega)
  obtain ⟨p,hds⟩:=tx.pair_and_heads _ _ pair headValues
  exact ⟨t,f,exec,halt,paid,rec,args,h,tx.pair.live,fun side=>(tx.head side).live,p,hds⟩
end NLARootBatch.RankStorage
end
