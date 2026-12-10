module

public import SpectralRegularisation.Implementation.RootGeneralGeneratorComposeWork

@[expose] public section

/-! The three left-factor products run successively, preserving the dense
auxiliary transform and the original thin factors. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralGenerator
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootGeneralAuxiliaryLayout
  NLARootGeneralAuxiliaryProduct NLAFFTClientCauchyDenseCanonicalData NLAStructuredCorrection
  NLAAuxiliaryCauchyNodes NLARootGeneralCandidate NLAFFTClientCauchyDenseTailData

open NLAUniformMatrixScheduler

def leftKernels {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) :=
  [callProgram yOnesPorts scheme,callProgram lOnesPorts scheme,callProgram lBlockPorts scheme]
def leftProgram {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  chainCode (leftKernels scheme) 0 (programSize (leftKernels scheme))++[.halt]

def leftClock (q R : ℕ) (g : Layout) :=
  (12+wholeClock 32 q R g.n g.r 1 g.leftSum)+1+
    ((12+wholeClock 32 q R g.n 1 1 g.leftBlock)+1+(12+wholeClock 32 q R g.n 1 g.r g.rightTop)+1)

theorem left_run {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    {g : Layout} {l z : Fin g.n → ℂ} {Q : Matrix (Fin g.n) (Fin g.r) ℂ}
    {G : Matrix (Fin g.r) (Fin g.n) ℂ} (s : MachineState) (pc : s.pc=0)
    (b : ThinBook g s) (live : Live g) (w : Words g l z Q G s) (gu : Guards l z) :
    ∃ t f,Step (leftProgram scheme) (leftClock q R g) g.endPtr s f t ∧
      rawMatrix f.memory g.leftSum g.n 1=cauchyArray (shiftedNodes 8) l*coordinates l z Q G*onesColumn g.n ∧
      rawMatrix f.memory g.leftBlock g.n g.r=cauchyArray (shiftedNodes 8) l*(-Q) := by
  have hA : g.cauchy ≤ g.endPtr := by dsimp [Layout.endPtr,Layout.auxiliary,Layout.coordinates];omega
  have hB : g.endPtr ≤ g.leftSum := by dsimp [Layout.leftSum];omega
  have hC : g.leftSum ≤ g.leftBlock := by dsimp [Layout.leftBlock];omega
  obtain ⟨ta,a,ha,ya⟩:=y_ones scheme hq s pc b live w gu
  obtain ⟨tb,c,hb,lc⟩:=l_ones scheme hq {a with pc:=0} rfl (carry_book ha b) live (carry_words ha w live hA) gu ya
  obtain ⟨td,d,hd,db⟩:=l_block scheme hq {c with pc:=0} rfl (carry_book hb (carry_book ha b)) live
    (carry_words hb (carry_words ha w live hA) live (hA.trans hB)) gu
  let ticks:=ta+1+(tb+1+(td+1+0))
  have st : {s with pc:=0}=s := by rw [←pc]
  have trace : ChainExecution (leftKernels scheme) s ticks d :=
    .cons _ _ s a d ta _ (st.symm ▸ ha.execution) ha.halted
      (.cons _ _ a c d tb _ hb.execution hb.halted (.cons _ [] c d d td 0 hd.execution hd.halted (.nil d)))
  have exec:=NLARootChargedChainEndpoint.chain_executes (leftKernels scheme) (programSize (leftKernels scheme))
    (by simp [leftKernels]) s d ticks pc trace
  let f:={d with pc:=programSize (leftKernels scheme)}
  have halt : Halted (leftProgram scheme) f := by
    have stop:=instruction_at_prefix (chainCode (leftKernels scheme) 0 (programSize (leftKernels scheme))) [] .halt
    rw [chainCode_length] at stop
    simpa only [Halted,leftProgram,f,programSize] using stop
  have both : Step (leftProgram scheme) (leftClock q R g) g.endPtr s f ticks := by
    refine ⟨exec,halt,?_,?_,?_,?_⟩
    · have hta:=ha.clock;have htb:=hb.clock;have htd:=hd.clock
      dsimp only [ticks,leftClock];omega
    · intro x hx
      exact (hd.memory x (hx.trans_le (hB.trans hC))).trans ((hb.memory x (hx.trans_le hB)).trans (ha.memory x hx))
    · intro i hi
      exact (hd.indices i hi).trans ((hb.indices i hi).trans (ha.indices i hi))
    · intro i hi
      exact (hd.reals i hi).trans ((hb.reals i hi).trans (ha.reals i hi))
  have ls:=carry_matrix hd (ptr:=g.leftSum) (r:=g.n) (c:=1) (by simp [Layout.leftBlock])
  exact ⟨_,_,both,ls.trans lc,db⟩

end NLARootGeneralGenerator
end
