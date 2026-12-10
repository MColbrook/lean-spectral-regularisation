module

public import SpectralRegularisation.Implementation.RootGeneralOriginalInverseReadyWork
public import SpectralRegularisation.Implementation.RootGeneralInverseReadyRecoveryWork

@[expose] public section

/-! Recover V and W with one fixed program. Its entry contains the
structured inverse of T and the original W₀. Its exit holds W=V W₀,
a certified two-sided inverse after the basis transformation X=X₀Y. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralInverse
open Matrix DeterministicSpectralRegularisation NLARootGeneralAuxiliaryLayout NLARootGeneralAuxiliaryProduct
  NLAAuxiliaryCauchyNodes NLAStructuredCorrection NLARootGeneralCandidate NLAFFTClientCauchyDenseCanonicalData
  NLAFFTClientStoredCandidatePrefix NLAFFTClientStoredCandidateMatrixPrefix NLABalancedRecoveryStageSequence

def recoverWProgram {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) :=
  sequenceProgram (readyRecovery scheme) (readyW scheme)

theorem recover_w {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    {g : Layout} {anchor oldW : ℕ} {l z : Fin g.n → ℂ} {Q : Matrix (Fin g.n) (Fin g.r) ℂ}
    {G : Matrix (Fin g.r) (Fin g.n) ℂ} (s : MachineState) (pc : s.pc=0)
    (b : Book g s) (a31 : bank s 31=anchor) (addr : bank s 1009=oldW)
    (live : NLARootGeneralAuxiliaryLayout.Live g) (ha : g.endPtr ≤ anchor) (old : oldW+2*g.n*g.n ≤ g.front)
    (words : Words g l z Q G s) (guards : Guards l z) (qword : rawMatrix s.memory g.qptr g.n g.r=Q)
    (inverse : rawMatrix s.memory g.auxiliary g.n g.n*
      (cauchyArray (shiftedNodes 8) l*coordinates l z Q G*cauchyArray z (shiftedNodes 12))=1) :
    ∃ (t : ℕ) (f : MachineState), execute (recoverWProgram scheme) t s=some f ∧ Halted (recoverWProgram scheme) f ∧
      t ≤ 13+recoveryClock q R g.n anchor+originalWClock q R g anchor ∧ WBook g anchor oldW f ∧ Prefix anchor s f ∧
      (∀ i : ℕ, 128047 ≤ i → f.indices i=s.indices i) ∧ (∀ i : ℕ, 32 ≤ i → f.registers i=s.registers i) ∧
      let V:=rawMatrix f.memory (coordinateInverseAddr g.n anchor) g.n g.n
      let Y:=coordinates l z Q G
      V*Y=1 ∧ Y*V=1 ∧ diagonal z*V-V*diagonal l=(V*Q)*(G*V) ∧
      rawMatrix f.memory (wAddr g anchor) g.n g.n=V*rawMatrix s.memory oldW g.n g.n := by
  obtain ⟨t,a,ea,hh,ct,ba,pa,ia,ra,vi,iv,disp⟩:=ready_recovery scheme hq s pc b a31 live ha words guards inverse
  let a0:={a with pc:=0}
  have b0 : RecoveryBook g anchor a0:=ba.transfer (fun _ _=>rfl)
  have pre : g.cauchy≤anchor := by dsimp [Layout.endPtr,Layout.auxiliary,Layout.coordinates] at ha;omega
  have low : g.front ≤ g.cauchy := by dsimp [Layout.cauchy,Layout.spare,Layout.identity,Layout.negative,Layout.ones,Layout.right];omega
  have wa : Words g l z Q G a0:=words.transfer live (fun x hx=>pa x (hx.trans_le pre))
  have qa : rawMatrix a0.memory g.qptr g.n g.r=Q :=
    (rawMatrix_prefix _ _ _ _ _ _ pa (live.qptr.trans (low.trans pre))).trans qword
  have aa : bank a0 1009=oldW := (ia 129009 (by decide)).trans addr
  let V:=rawMatrix a.memory (coordinateInverseAddr g.n anchor) g.n g.n
  obtain ⟨u,e,ee,he,cu,be,pe,ie,re,w⟩:=ready_w scheme hq a0 rfl b0 aa live ha old wa guards qa V rfl disp
  have ex:=execute_sequence (readyRecovery scheme) (readyW scheme) s a e t u ea hh ee
  let f:=relocateState (readyRecovery scheme).length e
  have vf : rawMatrix f.memory (coordinateInverseAddr g.n anchor) g.n g.n=V :=
    rawMatrix_prefix _ _ _ _ a0 f pe (by rfl)
  have orig : rawMatrix a0.memory oldW g.n g.n=rawMatrix s.memory oldW g.n g.n :=
    rawMatrix_prefix _ _ _ _ _ _ pa (old.trans (low.trans pre))
  have le : anchor ≤ recoveryEnd g.n anchor := by
    dsimp [recoveryEnd,coordinateInverseAddr,leftProductAddr,firstTransposeAddr,ukAddr];omega
  refine ⟨_,f,ex,halted_sequence _ _ _ he,by omega,be.transfer (fun _ _=>rfl),
    fun i hi=>(pe i (hi.trans_le le)).trans (pa i hi),?_,?_,?_⟩
  · intro i hi;exact (ie i hi).trans (ia i (by omega))
  · intro i hi;exact (re i hi).trans (ra i hi)
  · dsimp only
    rw [vf]
    refine ⟨vi,iv,disp,?_⟩
    change rawMatrix e.memory _ _ _=_
    rw [w,orig]

end NLARootGeneralInverse
end
