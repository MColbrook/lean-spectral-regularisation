module

public import SpectralRegularisation.Implementation.RootGeneralGeneratorRightWork
public import SpectralRegularisation.Implementation.RootGeneralGeneratorComposeWork
public import SpectralRegularisation.Implementation.RootGeneralGeneratorStackWork

@[expose] public section

/-! Write the first and middle rows of the right factor by two thin products,
then fill its final row. The stacked table is the physical right generator. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralGenerator
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootGeneralAuxiliaryLayout
  NLARootGeneralAuxiliaryProduct NLAFFTClientCauchyDenseCanonicalData NLAStructuredCorrection NLARootGeneralCandidate

def rightProgram {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) :=
  sequenceProgram (NLARootGeneralAuxiliaryRight.program scheme 7 19 14 24)
    (sequenceProgram (NLARootGeneralAuxiliaryRight.program scheme 1 18 5 25)
      (tableProgram 0 0 26 1 NLAComplexConstantFill.fillProgram))
def rightClock (q R : ℕ) (g : Layout) :=
  (7+NLASkinnyDenseProgram.rootClock q R g.n 1)+1+
    ((7+NLASkinnyDenseProgram.rootClock q R g.n g.r)+1+(13+(6*g.n+4)))

theorem right_run {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    {g : Layout} {l z : Fin g.n → ℂ} {Q : Matrix (Fin g.n) (Fin g.r) ℂ}
    {G : Matrix (Fin g.r) (Fin g.n) ℂ} (s : MachineState) (pc : s.pc=0)
    (b : ThinBook g s) (live : Live g) (w : Words g l z Q G s)
    (Y U : CMatrix g.n) (upper : rawMatrix s.memory g.cauchy g.n g.n=U)
    (middle : rawMatrix s.memory g.coordinates g.n g.n=Y*U) :
    ∃ t f,Step (rightProgram scheme) (rightClock q R g) g.rightTop s f t ∧
      rawMatrix f.memory g.rightTop (g.r+2) g.n=auxiliaryRight Y U G := by
  have h0 : g.coordinates ≤ g.rightTop := by
    dsimp [Layout.rightTop,Layout.leftBlock,Layout.leftSum,Layout.endPtr,Layout.auxiliary];omega
  have h1 : g.rightTop ≤ g.rightBlock := by dsimp [Layout.rightBlock];omega
  have h2 : g.rightBlock ≤ g.rightBottom := by dsimp [Layout.rightBottom];omega
  obtain ⟨ta,a,ha,top⟩:=right_top scheme hq s pc b Y U w.rowOnes middle
  let a0:={a with pc:=0}
  have wa : Words g l z Q G a0 := carry_words ha w live ((by dsimp [Layout.coordinates];omega : g.cauchy ≤ g.coordinates).trans h0)
  have ua : rawMatrix a0.memory g.cauchy g.n g.n=U :=
    (carry_matrix ha (by exact h0 : g.cauchy+2*g.n*g.n ≤ g.rightTop)).trans upper
  obtain ⟨tb,c,hb,mid⟩:=right_middle scheme hq a0 rfl (carry_book ha b) U G wa.generator ua
  have bc:=carry_book hb (carry_book ha b)
  obtain ⟨tc,d,hc',bottom'⟩:=fill_row {c with pc:=0} rfl bc.toBook 26
  rw [bc.rightBottom] at hc' bottom'
  have both:=ha.join (hb.join hc' h2) h1
  have topC : rawMatrix c.memory g.rightTop 1 g.n=onesRow g.n*Y*U :=
    (carry_matrix hb (by simp [Layout.rightBlock])).trans top
  have topD : rawMatrix d.memory g.rightTop 1 g.n=onesRow g.n*Y*U :=
    (carry_matrix hc' (by simpa [Layout.rightBlock] using h2)).trans topC
  have midD : rawMatrix d.memory g.rightBlock g.r g.n=G*U :=
    (carry_matrix hc' (by dsimp [Layout.rightBottom];nlinarith)).trans mid
  have vals:=physical_rows d.memory g.rightTop g.r g.n (onesRow g.n*Y*U) (G*U) (onesRow g.n) topD midD
    (by
      have eq : g.rightTop+2*g.n+2*g.r*g.n=g.rightBottom := by unfold Layout.rightBottom Layout.rightBlock;ring
      rwa [eq])
  exact ⟨_,_,both,vals⟩

end NLARootGeneralGenerator
end
