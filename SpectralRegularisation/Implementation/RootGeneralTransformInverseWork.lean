module

public import SpectralRegularisation.Implementation.RootGeneralGeneratedInverseWork
public import SpectralRegularisation.Implementation.RootGeneralAuxiliaryTransformFrameWork

@[expose] public section

/-! Transform the original normalized coordinate data, build its auxiliary
displacement, and invert it. The initial live memory and caller banks
are retained for recovery in the original basis. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralGenerator
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootGeneralAuxiliaryLayout
  NLAFFTClientCauchyDenseCanonicalData NLAStructuredCorrection NLAAuxiliaryCauchyNodes NLARootGeneralCandidate
  NLAFFTClientStoredCandidatePrefix NLAUniformMatrixScheduler

def transformInverseProgram {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  sequenceProgram (transformProgram scheme) (generatedInverseProgram scheme)

def transformInverseClock (q R : ℕ) (g : Layout) :=
  25+prepareClock g.n g.r+productClock q R g+1+generatedInverseClock q R g

theorem transform_inverse {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    {g : Layout} {l z : Fin g.n → ℂ} {Q : Matrix (Fin g.n) (Fin g.r) ℂ}
    {G : Matrix (Fin g.r) (Fin g.n) ℂ} (s : MachineState) (pc : s.pc=0) (layout : memoryLayout s=g)
    (hn : 1 ≤ g.n) (live : Live g) (raw : Raw g l z Q G s) (gu : Guards l z)
    (unit : IsUnit (cauchyArray (shiftedNodes 8) l*coordinates l z Q G*cauchyArray z (shiftedNodes 12))) :
    let T:=cauchyArray (shiftedNodes 8) l*coordinates l z Q G*cauchyArray z (shiftedNodes 12)
    ∃ ticks f,execute (transformInverseProgram scheme) ticks s=some f ∧ Halted (transformInverseProgram scheme) f ∧
      ticks ≤ transformInverseClock q R g ∧ PackBook g f ∧ Prefix g.front s f ∧
      (∀ i, 129000 ≤ i → f.indices i=s.indices i) ∧ (∀ i, 32 ≤ i → f.registers i=s.registers i) ∧
      Words g l z Q G f ∧ rawMatrix f.memory g.auxiliary g.n g.n*T=1 ∧
      T*rawMatrix f.memory g.auxiliary g.n g.n=1 := by
  dsimp only
  obtain ⟨u,b,eb,hb,cb,ib,rb,bk,pm,wb,upper,middle,stored⟩:=
    transform_with_frames scheme hq s pc layout live raw gu
  let b0:={b with pc:=0}
  have bbook : Book g b0:=bk.transfer (fun _ _=>rfl)
  have words : Words g l z Q G b0:=wb.transfer live (fun _ _=>rfl)
  have ub : IsUnit (rawMatrix b0.memory g.auxiliary g.n g.n) := stored.symm ▸ unit
  obtain ⟨v,d,ed,hd,cd,dk,pd,idg,rd,inv,rev⟩:=generated_inverse scheme hq b0 rfl bbook hn live words gu
    upper middle stored ub
  have trace:=execute_sequence (transformProgram scheme) (generatedInverseProgram scheme) s b d u v eb hb ed
  have before : g.front ≤ g.cauchy := by
    dsimp [Layout.cauchy,Layout.spare,Layout.identity,Layout.negative,Layout.ones,Layout.right]
    omega
  have rest : g.cauchy ≤ g.auxiliary := by dsimp [Layout.auxiliary,Layout.coordinates];omega
  refine ⟨_,_,trace,halted_sequence _ _ _ hd,?_,dk.transfer (fun _ _=>rfl),?_,?_,?_,?_,?_,?_⟩
  · unfold transformInverseClock
    omega
  · intro x hx
    exact (pd x (hx.trans_le (before.trans rest))).trans (pm x hx)
  · intro i hi
    exact (idg i hi).trans (ib i (by omega))
  · intro i hi
    exact (rd i hi).trans (rb i hi)
  · exact words.transfer live (fun x hx=>pd x (hx.trans_le rest))
  · exact stored ▸ inv
  · exact stored ▸ rev

end NLARootGeneralGenerator
end
