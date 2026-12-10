module

public import SpectralRegularisation.Implementation.RootGeneralAuxiliaryWordsWork

@[expose] public section

/-! Transport the actual auxiliary table values through the successive
disjoint writes. This lemma distinguishes the live prefix at every stage,
including the additional identity-padding scratch region. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralAuxiliaryLayout
open Matrix DeterministicSpectralRegularisation NLARootGeneralAuxiliaryProduct
  NLAFFTClientCauchyDenseCanonicalData NLAFFTClientResolventStoredSourceData
  NLAFFTClientStoredCandidatePrefix NLAFFTClientStoredCandidateMatrixPrefix
  NLAStructuredCorrection NLAAuxiliaryCauchyNodes

structure Raw (g : Layout) (l z : Fin g.n → ℂ) (Q : Matrix (Fin g.n) (Fin g.r) ℂ)
    (G : Matrix (Fin g.r) (Fin g.n) ℂ) (s : MachineState) : Prop where
  lambda : vectorWords g.n s.memory g.lambda=l
  query : vectorWords g.n s.memory g.query=z
  qptr : rawMatrix s.memory g.qptr g.n g.r=Q
  gen : rawMatrix s.memory g.gen g.r g.n=G

theorem prefix_join {m n : ℕ} {a b c : MachineState} (ab : Prefix m a b) (bc : Prefix n b c)
    (mn : m ≤ n) : Prefix m a c := fun x hx=>(bc x (hx.trans_le mn)).trans (ab x hx)

theorem table_meaning {g : Layout} {l z : Fin g.n → ℂ} {Q : Matrix (Fin g.n) (Fin g.r) ℂ}
    {G : Matrix (Fin g.r) (Fin g.n) ℂ} {s a b c d e : MachineState}
    (raw : Raw g l z Q G s) (live : Live g)
    (p1 : Prefix g.front s a) (p2 : Prefix g.right a b) (p3 : Prefix g.ones b c)
    (p4 : Prefix g.negative c d) (p5 : Prefix g.identity d e)
    (left : vectorWords g.n a.memory g.front=shiftedNodes 8)
    (right : vectorWords g.n b.memory g.right=shiftedNodes 12)
    (oc : rawMatrix c.memory g.ones g.n 1=onesColumn g.n)
    (orow : rawMatrix c.memory g.ones 1 g.n=onesRow g.n)
    (neg : rawMatrix d.memory g.negative g.n g.r= -rawMatrix c.memory g.qptr g.n g.r)
    (ident : rawMatrix e.memory g.identity g.n g.n=1) : Words g l z Q G e ∧ Prefix g.front s e := by
  have asc1 : g.front ≤ g.right := by dsimp [Layout.right];omega
  have asc2 : g.right ≤ g.ones := by dsimp [Layout.ones];omega
  have asc3 : g.ones ≤ g.negative := by dsimp [Layout.negative];omega
  have asc4 : g.negative ≤ g.identity := by dsimp [Layout.identity];omega
  have pCE:=prefix_join p4 p5 asc4
  have pBE:=prefix_join p3 pCE asc3
  have pAE:=prefix_join p2 pBE asc2
  have pSE:=prefix_join p1 pAE asc1
  have pSC:=prefix_join p1 (prefix_join p2 p3 asc2) asc1
  have qword : rawMatrix c.memory g.qptr g.n g.r=Q :=
    (rawMatrix_prefix _ _ _ _ _ _ pSC live.qptr).trans raw.qptr
  refine ⟨⟨(nodeVector_prefix _ _ _ _ _ pSE live.lambda).trans raw.lambda,
    (nodeVector_prefix _ _ _ _ _ pSE live.query).trans raw.query,
    (nodeVector_prefix _ _ _ _ _ pAE (by rfl)).trans left,
    (nodeVector_prefix _ _ _ _ _ pBE (by rfl)).trans right,
    (rawMatrix_prefix _ _ _ _ _ _ pCE (by simp [Layout.negative])).trans oc,
    (rawMatrix_prefix _ _ _ _ _ _ pCE (by simp [Layout.negative])).trans orow,
    ?_,(rawMatrix_prefix _ _ _ _ _ _ pSE live.gen).trans raw.gen,ident⟩,pSE⟩
  rw [rawMatrix_prefix _ _ _ _ _ _ p5 (by rfl : g.negative+2*g.n*g.r ≤ g.identity),neg,qword]

end NLARootGeneralAuxiliaryLayout
end
