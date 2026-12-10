module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorPrologDataWork

@[expose] public section

/-! Actual seven-stage projection/residual join. Every child trace is
constructed here. The caller supplies only the internal produced core,
source span and nonnegative stored flags; it supplies no successful trace,
norm value, inverse or residual. The complete factor must construct this
internal domain from its initializer and Gram-Schmidt loop invariant. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorPrologExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLALocalIterationLowNumeratorPrologProgram NLALocalIterationLowNumeratorCore
open NLALocalIterationLowNumeratorPrologData NLALocalIterationLowNumeratorLayout

theorem prologProgram_correct (original : MachineState) (j q : ℕ) (initial : MachineState)
    (hpc : initial.pc=0) (h : Core original j q initial) (hj : j < original.indices 1)
    (hs : original.indices 15+2*(original.indices 0*original.indices 1) <= original.indices 31)
    (hFlags : ∀ k : Fin (original.indices 1),0 <= initial.memory
      (NLALocalIterationLowNumeratorLayout.norms (original.indices 0) (original.indices 1) (original.indices 31)+k.val)) :
    ∃ ticks final,execute prologProgram ticks initial=some final ∧ Halted prologProgram final ∧
      ticks <= clock (original.indices 0) (original.indices 1) ∧ Result original j q initial final := by
  let d:=original.indices 0
  let r:=original.indices 1
  let F:=original.indices 31
  let X:=NLALocalIterationLowNumeratorLayout.input d r F
  let P:=NLALocalIterationLowNumeratorLayout.projection d r F
  let T:=transposeBuffer d r F
  let U:=basisPlain d r F
  let S:=sumVector d r F
  let R:=NLALocalIterationLowNumeratorLayout.residual d r F
  let N:=NLALocalIterationLowNumeratorLayout.norms d r F
  obtain ⟨tg,g,heG,htG,hG⟩:=NLALocalIterationLowNumeratorGatherExecution.gatherChain_correct
    original j q initial hpc h hj hs
  obtain ⟨td,vD,heD,htD,hD⟩:=NLALocalIterationLowNumeratorDotExecution.dotChain_correct original j q g hG.toCore
  have hFlagsD : ∀ k : Fin r,0 <= vD.memory (N+k.val) := by
    intro k
    have hNX : N+k.val < X := by dsimp [N,X,NLALocalIterationLowNumeratorLayout.input];omega
    have hNP : N+k.val < P := by dsimp [P,NLALocalIterationLowNumeratorLayout.projection];omega
    rw [hD.memory (N+k.val) (Or.inl hNP),hG.memory (N+k.val) (Or.inl hNX)]
    exact hFlags k
  obtain ⟨ts,vS,heS,htS,hS⟩:=NLALocalIterationLowNumeratorUnaryCalls.scaleChain_correct original j q vD hD.toCore hFlagsD
  obtain ⟨ta,vA,heA,htA,hA⟩:=NLALocalIterationLowNumeratorUnaryCalls.adjointChain_correct original j q vS hS.toCore
  obtain ⟨tu,vU,heU,htU,hU⟩:=NLALocalIterationLowNumeratorSumExecution.sumChain_correct original j q vA hA.toCore
  obtain ⟨tv,vV,heV,htV,hV⟩:=NLALocalIterationLowNumeratorResidualCalls.subtractChain_correct original j q vU hU.toCore
  obtain ⟨tz,z,heZ,htZ,hZ⟩:=NLALocalIterationLowNumeratorResidualCalls.squareChain_correct original j q vV hV.toCore
  have hBlocks:=prolog_blocks d r F
  change X+2*d <= P ∧ P+2*r <= T ∧ T+2*r <= U ∧ U+2*(r*d) <= S ∧ S+2*d <= R at hBlocks
  rcases hBlocks with ⟨hXP,hPT,hTU,hUS,hSR⟩
  have hResult : Result original j q initial z := by
    refine ⟨hZ.toCore,⟨g,vD,vS,vA,vU,vV,hG,hD,hS,hA,hU,hV,hZ⟩,?_,?_,?_⟩
    · intro x hx
      change x < X ∨ R+2*d <= x at hx
      exact (congrFun hZ.memory x).trans
        ((hV.memory x (by change x < R ∨ R+2*d <= x;omega)).trans
        ((hU.memory x (by change x < S ∨ S+2*d <= x;omega)).trans
        ((hA.memory x (by change x < T ∨ T+2*r <= x;omega)
          (by change x < U ∨ U+2*(r*d) <= x;omega)).trans
        ((hS.memory x (by change x < P ∨ P+2*r <= x;omega)).trans
        ((hD.memory x (by change x < P ∨ P+2*r <= x;omega)).trans
        (hG.memory x (by change x < X ∨ X+2*d <= x;omega)))))))
    · intro i hi
      exact (hZ.indices i hi).trans ((hV.indices i hi).trans ((hU.indices i hi).trans
        ((hA.indices i hi).trans ((hS.indices i hi).trans ((hD.indices i hi).trans (hG.indices i hi))))))
    · intro i hi
      exact (hZ.registers i hi).trans ((hV.registers i hi).trans ((hU.registers i hi).trans
        ((hA.registers i hi).trans ((hS.registers i hi).trans ((hD.registers i hi).trans (hG.registers i hi))))))
  let ticks:=tg+(td+(ts+(ta+(tu+(tv+tz)))))
  have hTrace : ChainExecution sources initial ticks z := by
    have ht:=NLALocalIterationLowNumeratorTraceAppend.append heG
      (NLALocalIterationLowNumeratorTraceAppend.append heD
      (NLALocalIterationLowNumeratorTraceAppend.append heS
      (NLALocalIterationLowNumeratorTraceAppend.append heA
      (NLALocalIterationLowNumeratorTraceAppend.append heU
      (NLALocalIterationLowNumeratorTraceAppend.append heV heZ)))))
    simpa only [sources,gatherSources,List.cons_append,List.nil_append] using ht
  refine ⟨ticks,{z with pc:=size},chain_executes initial z ticks hpc hTrace,
    prolog_halted _ rfl,?_,result_output_pc hResult size⟩
  dsimp [NLALocalIterationLowNumeratorDotExecution.dotClock,NLALocalIterationLowNumeratorSumExecution.sumClock,
    NLAGeneralRectangularProductProgram.clock] at htD htU
  dsimp [NLALocalIterationLowAdjointProgram.clock,NLALocalIterationLowAdjointProgram.bodyBound] at htA
  change tg <= 28*d+35 at htG
  change ts <= 42*r+12 at htS
  change tv <= 18*d+13 at htV
  change tz <= 10*d+12 at htZ
  dsimp [ticks,clock]
  change tg+(td+(ts+(ta+(tu+(tv+tz))))) <= 101*(d*r)+140*d+74*r+140
  nlinarith only [htG,htD,htS,htA,htU,htV,htZ]

end NLALocalIterationLowNumeratorPrologExecution
end
