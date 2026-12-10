module

public import SpectralRegularisation.Implementation.RootBatchCompactRankSemanticWordsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.RankStorage
open Matrix DeterministicSpectralRegularisation NLAGeneralRectangularProductWords NLARootBatch.Gather
 NLAFFTClientCauchyDenseCanonicalData NLAFFTClientResolventStoredSourceData NLARootBatch.ExactHead
 NLARootGeneralCandidate NLAResolventTrueVectors NLARootBatch.Pairing
structure SourceTransfers (n r l : ℕ) (a b : MachineState) : Prop where
  node : Transferred a b 113707 (2*n)
  pole : Transferred a b 187170 (2*n)
  right : Transferred a b 187171 (2*(n*r))
  core : Transferred a b 187173 (2*(r*l))
  sh : Transferred a b 187172 (2*(l*n))
  radj : Transferred a b 113711 (2*(r*n))
  ladj : Transferred a b 113712 (2*(n*l))
  pair : Transferred a b 140017 (2*n)
  head : ∀ side, Transferred a b (leasedSlot side) n

theorem SourceTransfers.call {n r l : ℕ}{D : SourceData n r l}{z : Fin n→ℂ}{a b : MachineState}
    (m : SourceTransfers n r l a b)(actual : CallSource D z a)
    (ports : ∀ i∈[187200,187201,187202],b.indices i=a.indices i) : CallSource D z b := by
  refine ⟨(ports _ (by decide)).trans actual.order,(ports _ (by decide)).trans actual.right,(ports _ (by decide)).trans actual.left,
    m.pole.live,m.right.live,m.core.live,m.sh.live,m.node.live,?_,m.node.vector.trans actual.target⟩
  constructor
  · exact m.pole.vector.trans actual.words.eigenvalues
  · exact m.right.matrix.trans (by funext i j;exact Q_word D _ _ _ _ _ actual.words i j)
  · exact m.core.matrix.trans (by funext i j;exact F_word D _ _ _ _ _ actual.words i j)
  · exact m.sh.matrix.trans (by funext i j;exact SH_word D _ _ _ _ _ actual.words i j)

theorem SourceTransfers.adjugates {n r l : ℕ}{D : SourceData n r l}{z : Fin n→ℂ}{pick : Selected D z}{a b : MachineState}
    (m : SourceTransfers n r l a b)(actual : AbsoluteAdjugateSources D z pick a)
    (ports : ∀ i∈[181210,181211],b.indices i=a.indices i) : AbsoluteAdjugateSources D z pick b := by
  refine ⟨(ports _ (by decide)).trans actual.rightWidth,(ports _ (by decide)).trans actual.leftWidth,
      m.radj.live,m.ladj.live,?_,?_⟩
  · intro j i;exact (congrFun (congrFun m.radj.matrix j) i).trans (actual.R j i)
  · intro i j;exact (congrFun (congrFun m.ladj.matrix i) j).trans (actual.L i j)
end NLARootBatch.RankStorage
end
