module

public import SpectralRegularisation.Implementation.RootGeneralAuxiliaryThinLayoutWork
public import SpectralRegularisation.Implementation.RootGeneralAuxiliaryRightProductWork
public import SpectralRegularisation.Implementation.RootGeneralAuxiliaryTableKernelsWork

@[expose] public section

/-! Public effects of a thin operation. The left Cauchy calls read actual
stored words. Each writes its new factor at the current live frontier. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralGenerator
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLARootGeneralAuxiliaryLayout
  NLARootGeneralAuxiliaryProduct NLAFFTClientCauchyDenseCanonicalData NLAStructuredCorrection
  NLAAuxiliaryCauchyNodes NLARootGeneralCandidate NLAFFTClientCauchyDenseTailData
  NLAFFTClientStoredCandidatePrefix NLAFFTClientStoredCandidateMatrixPrefix

structure Step (p : Program) (cost frontier : ℕ) (s f : MachineState) (ticks : ℕ) : Prop where
  execution : execute p ticks s=some f
  halted : Halted p f
  clock : ticks ≤ cost
  memory : Prefix frontier s f
  indices : ∀ i, 128000 ≤ i → f.indices i=s.indices i
  reals : ∀ i, 32 ≤ i → f.registers i=s.registers i

theorem of_called {q R n w cols rhs output base ticks : ℕ} {p : Ports}
    {scheme : NLAFixedRankMatrix.Scheme q R} {A : CMatrix n} {s f : MachineState}
    (h : Called p scheme n w cols rhs output base A s f ticks) (le : output ≤ base) :
    Step (callProgram p scheme) (12+wholeClock 32 q R n w cols base) output s f ticks :=
  ⟨h.execution,h.halted,h.clock,fun x hx=>h.memory x (hx.trans_le le) (Or.inl hx),
    fun i hi=>h.indices i (by omega),h.reals⟩

theorem y_ones {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    {g : Layout} {l z : Fin g.n → ℂ} {Q : Matrix (Fin g.n) (Fin g.r) ℂ}
    {G : Matrix (Fin g.r) (Fin g.n) ℂ} (s : MachineState) (pc : s.pc=0)
    (b : ThinBook g s) (live : Live g) (w : Words g l z Q G s) (gu : Guards l z) :
    ∃ ticks f,Step (callProgram yOnesPorts scheme) (12+wholeClock 32 q R g.n g.r 1 g.leftSum)
      g.endPtr s f ticks ∧ rawMatrix f.memory g.endPtr g.n 1=coordinates l z Q G*onesColumn g.n := by
  have args : Args g.n g.r 1 g.lambda g.query g.negative g.gen g.ones g.endPtr g.leftSum
      (run (argCode yOnesPorts) s) := by
    simpa only [yOnesPorts,b.order,b.rank,b.one,b.lambda,b.query,b.negative,b.gen,b.ones,b.endPtr,b.leftSum]
      using arg_values yOnesPorts s
  obtain ⟨t,f,h⟩:=call_correct yOnesPorts scheme hq s pc args (thin_spans live).1
    l z w.lambda w.query gu.oldSimple gu.querySimple (fun i j=>(gu.apart i j).symm)
    (coordinates l z Q G) (by rw [w.negative,w.generator,Matrix.neg_mul];exact coordinates_displacement _ _ _ _ gu.apart)
  exact ⟨t,f,of_called h (by dsimp [Layout.leftSum];omega),by rw [h.product,w.columnOnes]⟩

theorem l_ones {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    {g : Layout} {l z : Fin g.n → ℂ} {Q : Matrix (Fin g.n) (Fin g.r) ℂ}
    {G : Matrix (Fin g.r) (Fin g.n) ℂ} (s : MachineState) (pc : s.pc=0)
    (b : ThinBook g s) (live : Live g) (w : Words g l z Q G s) (gu : Guards l z)
    (y : rawMatrix s.memory g.endPtr g.n 1=coordinates l z Q G*onesColumn g.n) :
    ∃ ticks f,Step (callProgram lOnesPorts scheme) (12+wholeClock 32 q R g.n 1 1 g.leftBlock)
      g.leftSum s f ticks ∧ rawMatrix f.memory g.leftSum g.n 1=
        cauchyArray (shiftedNodes 8) l*coordinates l z Q G*onesColumn g.n := by
  have args : Args g.n 1 1 g.front g.lambda g.ones g.ones g.endPtr g.leftSum g.leftBlock
      (run (argCode lOnesPorts) s) := by
    simpa only [lOnesPorts,b.order,b.one,b.front,b.lambda,b.ones,b.endPtr,b.leftSum,b.leftBlock]
      using arg_values lOnesPorts s
  have away (i j : Fin g.n) : shiftedNodes 8 i≠l j :=
    shiftedNodes_apart_of_norm_bound 8 2 (by norm_num) (by norm_num) _ (gu.referenceNorm j) i
  obtain ⟨t,f,h⟩:=call_correct lOnesPorts scheme hq s pc args (thin_spans live).2.1
    (shiftedNodes 8) l w.leftNodes w.lambda (shiftedNodes_injective 8) gu.oldSimple away
    (cauchyArray (shiftedNodes 8) l) (by rw [w.columnOnes,w.rowOnes];exact cauchyArray_displacement _ _ away)
  exact ⟨t,f,of_called h (by dsimp [Layout.leftBlock];omega),by rw [h.product,y,Matrix.mul_assoc]⟩

theorem l_block {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    {g : Layout} {l z : Fin g.n → ℂ} {Q : Matrix (Fin g.n) (Fin g.r) ℂ}
    {G : Matrix (Fin g.r) (Fin g.n) ℂ} (s : MachineState) (pc : s.pc=0)
    (b : ThinBook g s) (live : Live g) (w : Words g l z Q G s) (gu : Guards l z) :
    ∃ ticks f,Step (callProgram lBlockPorts scheme) (12+wholeClock 32 q R g.n 1 g.r g.rightTop)
      g.leftBlock s f ticks ∧ rawMatrix f.memory g.leftBlock g.n g.r=cauchyArray (shiftedNodes 8) l*(-Q) := by
  have args : Args g.n 1 g.r g.front g.lambda g.ones g.ones g.negative g.leftBlock g.rightTop
      (run (argCode lBlockPorts) s) := by
    simpa only [lBlockPorts,b.order,b.one,b.rank,b.front,b.lambda,b.ones,b.negative,b.leftBlock,b.rightTop]
      using arg_values lBlockPorts s
  have away (i j : Fin g.n) : shiftedNodes 8 i≠l j :=
    shiftedNodes_apart_of_norm_bound 8 2 (by norm_num) (by norm_num) _ (gu.referenceNorm j) i
  obtain ⟨t,f,h⟩:=call_correct lBlockPorts scheme hq s pc args (thin_spans live).2.2
    (shiftedNodes 8) l w.leftNodes w.lambda (shiftedNodes_injective 8) gu.oldSimple away
    (cauchyArray (shiftedNodes 8) l) (by rw [w.columnOnes,w.rowOnes];exact cauchyArray_displacement _ _ away)
  exact ⟨t,f,of_called h (by dsimp [Layout.rightTop];omega),by rw [h.product,w.negative]⟩

end NLARootGeneralGenerator
end
