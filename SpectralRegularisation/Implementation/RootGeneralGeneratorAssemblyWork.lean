module

public import SpectralRegularisation.Implementation.RootGeneralGeneratorPackLayoutWork
public import SpectralRegularisation.Implementation.RootGeneralGeneratorTransposeWork
public import SpectralRegularisation.Implementation.RootGeneralGeneratorRightWork
public import SpectralRegularisation.Implementation.RootGeneralGeneratorStackWork

@[expose] public section

/-! Assemble the ordinary left generator by transposing its thin middle
and final pieces into adjacent rows, then transposing the whole table. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralGenerator
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootGeneralAuxiliaryLayout
  NLARootGeneralAuxiliaryProduct NLAFFTClientCauchyDenseCanonicalData NLAStructuredCorrection NLARootGeneralCandidate
  NLAOrdinaryRectangularTransposeData NLAOrdinaryRectangularTransposeProgram

def assemblyProgram : Program :=
  sequenceProgram (tableProgram 0 0 27 1 NLAComplexConstantFill.fillProgram)
    (sequenceProgram (trProgram 0 1 23 28) (sequenceProgram (trProgram 0 7 22 29) (trProgram 32 0 27 30)))

def assemblyClock (g : Layout) := (13+(6*g.n+4))+1+
    ((6+transposeClock g.n g.r)+1+((6+transposeClock g.n 1)+1+(6+transposeClock (g.r+2) g.n)))

theorem assembly_run {g : Layout} (s : MachineState) (pc : s.pc=0) (b : PackBook g s) (hn : 1 ≤ g.n)
    (L Y : CMatrix g.n) (Q : Matrix (Fin g.n) (Fin g.r) ℂ)
    (block : rawMatrix s.memory g.leftBlock g.n g.r=L*(-Q))
    (last : rawMatrix s.memory g.leftSum g.n 1=L*Y*onesColumn g.n) :
    ∃ t f, Step assemblyProgram (assemblyClock g) g.rightEnd s f t ∧
      rawMatrix f.memory (leftOutput g) g.n (g.r+2)=auxiliaryLeft L Y Q := by
  have h0 : g.rightEnd ≤ blockT g := by dsimp [blockT];omega
  have h1 : blockT g ≤ lastT g := by dsimp [lastT];omega
  have h2 : lastT g ≤ leftOutput g := by dsimp [leftOutput];omega
  have ls : g.leftSum+2*g.n*1 ≤ g.rightEnd := by
    dsimp [Layout.rightEnd,Layout.rightBottom,Layout.rightBlock,Layout.rightTop,Layout.leftBlock]
    simp only [Nat.mul_one];omega
  have lb : g.leftBlock+2*g.n*g.r ≤ g.rightEnd := by
    dsimp [Layout.rightEnd,Layout.rightBottom,Layout.rightBlock,Layout.rightTop];omega
  obtain ⟨ta,a,ha,top⟩:=fill_row s pc b.toBook 27
  rw [b.rightEnd] at ha top
  have ba : PackBook g {a with pc:=0}:=b.transfer ha.indices
  have inA:=transpose_args 0 1 23 28 {a with pc:=0}
  rw [ba.order,ba.rank,ba.leftBlock,ba.blockT] at inA
  obtain ⟨tb,c,hb,ct⟩:=transpose_call 0 1 23 28 {a with pc:=0} rfl inA (transpose_spans g hn).1
  have bc : PackBook g {c with pc:=0}:=ba.transfer hb.indices
  have inC:=transpose_args 0 7 22 29 {c with pc:=0}
  rw [bc.order,bc.one,bc.leftSum,bc.lastT] at inC
  obtain ⟨td,d,hd,dt⟩:=transpose_call 0 7 22 29 {c with pc:=0} rfl inC (transpose_spans g hn).2.1
  have bd : PackBook g {d with pc:=0}:=bc.transfer hd.indices
  have inD:=transpose_args 32 0 27 30 {d with pc:=0}
  rw [bd.width,bd.order,bd.rightEnd,bd.leftOut] at inD
  obtain ⟨te,e,he,et⟩:=transpose_call 32 0 27 30 {d with pc:=0} rfl inD (transpose_spans g hn).2.2
  have onA : rawMatrix a.memory g.rightEnd 1 g.n=(onesColumn g.n).transpose := by
    rw [top];rfl
  have onC : rawMatrix c.memory g.rightEnd 1 g.n=(onesColumn g.n).transpose :=
    (carry_matrix hb (by simp [blockT])).trans onA
  have onD : rawMatrix d.memory g.rightEnd 1 g.n=(onesColumn g.n).transpose :=
    (carry_matrix hd (by simpa [blockT] using h1)).trans onC
  have bcA : rawMatrix a.memory g.leftBlock g.n g.r=L*(-Q) := (carry_matrix ha lb).trans block
  have bcC : rawMatrix c.memory (blockT g) g.r g.n=(L*(-Q)).transpose := by
    change rawMatrix c.memory (blockT g) g.r g.n=(rawMatrix a.memory g.leftBlock g.n g.r).transpose at ct
    rwa [bcA] at ct
  have bcD : rawMatrix d.memory (blockT g) g.r g.n=(L*(-Q)).transpose :=
    (carry_matrix hd (by dsimp [lastT];nlinarith)).trans bcC
  have la : rawMatrix a.memory g.leftSum g.n 1=L*Y*onesColumn g.n := (carry_matrix ha ls).trans last
  have lc : rawMatrix c.memory g.leftSum g.n 1=L*Y*onesColumn g.n := (carry_matrix hb (ls.trans h0)).trans la
  have ld : rawMatrix d.memory (lastT g) 1 g.n=(L*Y*onesColumn g.n).transpose := by
    change rawMatrix d.memory (lastT g) 1 g.n=(rawMatrix c.memory g.leftSum g.n 1).transpose at dt
    rwa [lc] at dt
  have mid : rawMatrix d.memory (g.rightEnd+2*g.n) g.r g.n=(L*(-Q)).transpose := bcD
  have bot : rawMatrix d.memory (g.rightEnd+2*g.n+2*g.r*g.n) 1 g.n=(L*Y*onesColumn g.n).transpose := by
    have addr : g.rightEnd+2*g.n+2*g.r*g.n=lastT g := by unfold lastT blockT;ring
    rwa [addr]
  have both:=ha.join (hb.join (hd.join he h2) h1) h0
  exact ⟨_,_,both,et.trans (physical_left _ _ L Y Q onD mid bot)⟩

end NLARootGeneralGenerator
end
