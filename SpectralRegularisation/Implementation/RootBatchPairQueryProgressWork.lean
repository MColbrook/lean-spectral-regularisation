module

public import SpectralRegularisation.Implementation.RootBatchPairHardwareQueryWork
public import SpectralRegularisation.Implementation.RootBatchCompleteMarkedCofactorLaneWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.Pairing
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootGeneralCandidate NLAResolventVectorAccuracy
open NLAGeneralRectangularProductWords
def pairSourcePorts:List ℕ:=[187201,187202,187203,187204,187205,187206,31]
structure PairProgress {n r s:ℕ} (D:SourceData n r s) (z:Fin n→ℂ) (pick:Selected D z) (a f:MachineState) (j:ℕ):Prop where
  cursor:f.indices 187207=j
  keep:∀ k,k∈pairSourcePorts → f.indices k=a.indices k
  old:∀ x,x<a.indices 187206 → f.memory x=a.memory x
  words:∀ i:Fin n,i.val<j → NLAPolynomialDegree.readComplex f.memory (a.indices 187206) i.val=sourcePairing D (z i) (pick.rc i) (pick.lr i)
theorem initial_pair_progress {n r s:ℕ} (D:SourceData n r s) (z:Fin n→ℂ) (pick:Selected D z) (a:MachineState)
    (zero:a.indices 187207=0):PairProgress D z pick a a 0:=⟨zero,fun _ _=>rfl,fun _ _=>rfl,fun _ hit=>by omega⟩
theorem PairProgress.scene {n r s j:ℕ} {D:SourceData n r s} {z:Fin n→ℂ} {pick:Selected D z} {a b:MachineState}
    (p:PairProgress D z pick a b j) (scene:PairTableScene D z pick a):PairTableScene D z pick b:=by
  have idx:=p.keep
  have l:=idx 187205 (by decide);have r:=idx 187203 (by decide);have q:=idx 187204 (by decide)
  have bse:=idx 187206 (by decide);have fr:=idx 31 (by decide)
  refine ⟨(idx _ (by decide)).trans scene.rightRank,(idx _ (by decide)).trans scene.leftRank,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [l,bse];exact scene.leftLive
  · rw [r,bse];exact scene.rightLive
  · rw [q,bse];exact scene.jetLive
  · rw [fr,bse];exact scene.arena
  · intro i α;rw [l];apply Eq.trans _ (scene.left i α);apply read_prefix _ _ _ _ _ p.old
    exact (left_end _ n _ _ _ i.isLt α.isLt).trans (by simpa [Nat.mul_assoc] using scene.leftLive)
  · intro i β;rw [r];apply Eq.trans _ (scene.right i β);apply read_prefix _ _ _ _ _ p.old
    exact (left_end _ n _ _ _ i.isLt β.isLt).trans (by simpa [Nat.mul_assoc] using scene.rightLive)
  · intro i α β;rw [q];apply Eq.trans _ (scene.jet i α β);apply read_prefix _ _ _ _ _ p.old
    have e:=NLALocalIterationCauchyMatrixLayout.entry_lt _ _ α.val β.val α.isLt β.isLt
    exact (left_end _ n _ _ _ i.isLt (by simpa only [Nat.mul_comm s _] using e)).trans (by simpa [Nat.mul_assoc] using scene.jetLive)
theorem pair_query_front {a f:MachineState} {t:ℕ} (go:execute onePairQuery t a=some f):f.indices 31=a.indices 31:=by
  apply execute_keeps_index _ _ _ _ _ _ go;unfold programKeepsIndex;decide +kernel
end NLARootBatch.Pairing
end
