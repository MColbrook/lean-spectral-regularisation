module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdStoppedNodeRunWork
public import SpectralRegularisation.Implementation.PolynomialHalfGcdContinuingStateWork
public import SpectralRegularisation.Implementation.PolynomialHalfGcdClockBoundsWork

@[expose] public section

/-! Retains actual call/child/return ticks of the author's frozen stopped-node
proof. The SAME controller and all semantic/frontier conclusions are reused. -/
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
namespace NLAPolynomialHalfGcdTimedStopped
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
open NLAPolynomialHalfGcdProgram NLAPolynomialHalfGcdRunSpec NLAPolynomialHalfGcdNodeSpec
open NLAPolynomialHalfGcdBounds NLAPolynomialHalfGcdLeading NLAPolynomialHalfGcdLift NLAPolynomialHalfGcdAlgebra
open NLAPolynomialFirstChildEntry (parentMetadata)
open NLAResultantScalarFactorMachine (word)
attribute [local irreducible] rootProgram address blockLengths
theorem stopped_node_timed (radix B : ℕ) (timeBudget : ℕ → ℕ) (hk : 2 ≤ radix) (f g : Polynomial ℂ) (initial : MachineState)
    (input : NodeInputs radix B f g initial) (hg : g ≠ 0) (hNonconstant : 0 < f.natDegree)
    (induction : ∀ u v start, u.natDegree < f.natDegree → NodeInputs radix B u v start →
      ∃ ticks final, NodeRun radix B u v start ticks final ∧ ticks ≤ timeBudget (u.natDegree+1))
    (hStop : let m := (f.natDegree+1)/2
      let c := (f.natDegree-m+1)/2
      let R := partialTransform (m+c) f g
      (act R f g).2 = 0 ∨ (act R f g).2.natDegree < m) :
    ∃ ticks final, NodeRun radix B f g initial ticks final ∧ ticks ≤ timeBudget (NLAPolynomialHalfGcdContinuingState.firstRank f)+NLAPolynomialHalfGcdClockBounds.firstLocal radix B (f.natDegree+1) := by
  let P := f.natDegree+1
  let m := P/2
  let a := (highPart m f).natDegree+1
  let C := 10000*(radix+1)
  let stride := (4+67*radix)*P
  obtain ⟨tCall,ready,childInitial,call,inputReady,countReady,degreeReady,memoryReady,indexReady,registerReady,
    weightReady,leadingReady,inputChild,rankChild,cursorChild,arenaChild,stackChild,frontierChild,
    boundFrame,naturalFrame,scalarFrame,memoryChild,indexChild,registerChild,costCall⟩ :=
    NLAPolynomialHalfGcdRawFirstCall.raw_first_call radix B f g initial input hg hNonconstant
  obtain ⟨tChild,current,childRun,childCost⟩ := induction (highPart m f) (highPart m g) childInitial rankChild inputChild
  have readyArena : ready.indices 1600 = initial.indices 1600 := indexReady 1600 (by decide) (by decide) (by decide)
  have readyFrontier : ready.indices 1601 = initial.indices 1601 := indexReady 1601 (by decide) (by decide) (by decide)
  have readyStack : ready.indices 1605 = initial.indices 1605 := indexReady 1605 (by decide) (by decide) (by decide)
  have readyCursor : ready.indices 1590 = initial.indices 1590 := indexReady 1590 (by decide) (by decide) (by decide)
  have fEnd : ready.indices 1502+2*P ≤ ready.indices 1601 := inputReady.first_before
  have gEnd : ready.indices 1503+2*ready.indices 1501 ≤ ready.indices 1601 := inputReady.second_before
  have mBound : ready.indices 1501 ≤ P := inputReady.second_count
  have currentArena : current.indices 1600 = ready.indices 1600 := childRun.completed.arena.trans arenaChild
  have currentStack : current.indices 1605 = ready.indices 1605 := childRun.completed.stack.trans stackChild
  have currentCursor : current.indices 1590 = ready.indices 1590+39 := childRun.completed.cursor.trans cursorChild
  have frontierMono : ready.indices 1601 ≤ current.indices 1601 := by
    have h := childRun.completed.frontier_mono
    rw [frontierChild] at h
    omega
  have readyBelow : ready.indices 1600+ready.indices 1601 ≤ ready.indices 1605 := by
    have h := inputReady.arena_room
    change ready.indices 1600+ready.indices 1601+C*P^2 ≤ ready.indices 1605 at h
    omega
  have oldMemory (x : ℕ) (hx : x < ready.indices 1600+ready.indices 1601) : current.memory x = ready.memory x := by
    rw [NLAPolynomialHalfGcdRunFrame.before_frontier radix B _ _ _ _ _ childRun x (by
      rw [arenaChild,frontierChild]
      omega)]
    exact memoryChild x (Or.inl hx) (Or.inl (by omega))
  have oldComplex (base count i : ℕ) (hi : i < count)
      (hEnd : base+2*count ≤ ready.indices 1600+ready.indices 1601) :
      readComplex current.memory base i = readComplex ready.memory base i :=
    NLAPolynomialEuclideanMatrix.readComplex_before ready.memory current.memory base count _ i hi hEnd oldMemory
  let values := List.ofFn (fun j : Fin 31 => parentMetadata ready m j.val)
  let scalars := fun i => ready.registers (32+i)
  have get (i : ℕ) (hi : i < 31) : values.getD i 0 = parentMetadata ready m i :=
    NLAPolynomialHalfGcdRunFrame.saved_values_getD ready m i hi
  have hLength : values.length = 31 := List.length_ofFn
  have hBound : ∀ q ∈ values, q ≤ B := NLAPolynomialHalfGcdRunFrame.saved_values_bound ready m B boundFrame
  have hParent : values.getD 0 0 = P := by rw [get 0 (by decide)];exact inputReady.first_count
  have hSecond : values.getD 1 0 = ready.indices 1501 := by rw [get 1 (by decide)];rfl
  have hStage : values.getD 6 0 = 1 := by rw [get 6 (by decide)];simp [parentMetadata]
  have hShift : values.getD 15 0 = m := by rw [get 15 (by decide)];simp [parentMetadata]
  have hDegree : values.getD 10 0 = f.natDegree := by rw [get 10 (by decide)];exact degreeReady
  have fRel : values.getD 2 0 = ready.indices 1502 := by rw [get 2 (by decide)];rfl
  have gRel : values.getD 3 0 = ready.indices 1503 := by rw [get 3 (by decide)];rfl
  have keepStack (i : ℕ) (hi : i < 39) :
      current.memory (ready.indices 1605+ready.indices 1590+i) = childInitial.memory (ready.indices 1605+ready.indices 1590+i) := by
    apply NLAPolynomialHalfGcdRunFrame.ancestor_stack radix B _ _ _ _ _ childRun
    · rw [stackChild];omega
    · rw [stackChild,cursorChild];omega
  have naturals : ∀ i < 31, current.memory (current.indices 1605+(current.indices 1590-39)+i) = (values.getD i 0 : ℝ) := by
    intro i hi
    rw [currentStack,currentCursor,show ready.indices 1590+39-39=ready.indices 1590 by omega,
      keepStack i (by omega),naturalFrame i hi,get i hi]
  have scalarWords : ∀ i < 8, current.memory (current.indices 1605+current.indices 1590-8+i) = scalars i := by
    intro i hi
    rw [currentStack,currentCursor]
    have addr : ready.indices 1605+(ready.indices 1590+39)-8+i = ready.indices 1605+ready.indices 1590+(31+i) := by omega
    rw [addr,keepStack (31+i) (by omega)]
    simpa only [scalars,Nat.add_assoc] using scalarFrame i hi
  have fBefore : values.getD 2 0+2*P ≤ current.indices 1601 := by
    rw [fRel]
    exact fEnd.trans frontierMono
  have gBefore : values.getD 3 0+2*ready.indices 1501 ≤ current.indices 1601 := by
    rw [gRel]
    exact gEnd.trans frontierMono
  have fWords : ∀ i < P, readComplex current.memory (current.indices 1600+values.getD 2 0) i = f.coeff i := by
    intro i hi
    rw [currentArena,fRel,oldComplex _ P i hi (by omega)]
    exact inputReady.first_words i hi
  have gWords : ∀ i < ready.indices 1501, readComplex current.memory (current.indices 1600+values.getD 3 0) i = g.coeff i := by
    intro i hi
    rw [currentArena,gRel,oldComplex _ (ready.indices 1501) i hi (by omega)]
    exact inputReady.second_words i hi
  obtain ⟨tReturn,final,returned,completed,frontierFinal,memoryFinal,indexFinal,registerFinal,costReturn⟩ :=
    NLAPolynomialHalfGcdFirstStop.first_child_stop_completed radix (ready.indices 1501) B hk f g input.first_nonzero hNonconstant
      input.degree_order inputReady.second_count inputReady.second_support initial childInitial current childRun.completed
      values scalars hLength hBound hParent hSecond hStage hShift hDegree leadingReady weightReady
      (currentArena.trans readyArena) (by rw [currentCursor,readyCursor]) (currentStack.trans readyStack)
      (by rw [←readyFrontier];exact frontierMono) naturals scalarWords fBefore gBefore fWords gWords hStop
  have callChild := NLAScalarTrialSelector.execute_trans _ tCall tChild initial childInitial current call childRun.execution
  have execution := NLAScalarTrialSelector.execute_trans _ (tCall+tChild) tReturn initial current final callChild returned
  have childRank : a < P := by
    change (highPart m f).natDegree+1 < f.natDegree+1
    have h : (highPart m f).natDegree < f.natDegree := rankChild
    omega
  let prep := 2*((P-m)+(ready.indices 1501-m))
  let ret := 12*P+4*stride
  have prepBound : prep ≤ 4*P := by dsimp [prep];omega
  have localBound : prep+ret ≤ C*P := by
    have h : 32+268*radix ≤ C := by dsimp [C];omega
    calc
      prep+ret ≤ 4*P+(12*P+4*((4+67*radix)*P)) := Nat.add_le_add_right prepBound _
      _ = (32+268*radix)*P := by ring
      _ ≤ C*P := Nat.mul_le_mul_right P h
  have budget : prep+C*a^2+ret ≤ C*P^2 := by
    have h := NLAPolynomialRecursionBudget.accumulated_arena_budget C P a 0 (prep+ret) (C*a^2) 0
      childRank (by dsimp [P];omega) (by omega) localBound le_rfl (by simp)
    omega
  have frontier : final.indices 1601 ≤ initial.indices 1601+C*P^2 := by
    have h := childRun.frontier_bound
    change current.indices 1601 ≤ childInitial.indices 1601+C*a^2 at h
    have fFinal : final.indices 1601 = current.indices 1601+ret := by simpa only [ret,stride,P,Nat.add_assoc] using frontierFinal
    change childInitial.indices 1601 = ready.indices 1601+prep at frontierChild
    rw [readyFrontier] at frontierChild
    omega
  have run : NodeRun radix B f g initial (tCall+tChild+tReturn) final := by
    refine {
      execution := execution
      completed := completed
      frontier_bound := frontier
      encoded_bound := frontier.trans input.encoded_room
      arena_bound := ?_
      memory_frame := ?_
      index_frame := ?_
      register_frame := ?_ }
    · exact (Nat.add_le_add_left frontier (initial.indices 1600)).trans (by simpa only [Nat.add_assoc] using input.arena_room)
    · intro x hx hs
      have currentBelowFinal : current.indices 1601 ≤ final.indices 1601 := by rw [frontierFinal];omega
      have readyBelowCurrent : ready.indices 1601 ≤ current.indices 1601 := frontierMono
      have memReturn := memoryFinal x (by rw [currentArena,readyArena];omega)
      rw [memReturn]
      have memRun := childRun.memory_frame x (by rw [arenaChild,readyArena];omega) (by
        rw [stackChild,readyStack,cursorChild,readyCursor]
        change x < initial.indices 1605+(initial.indices 1590+39) ∨
          initial.indices 1605+(initial.indices 1590+39)+39*a ≤ x
        dsimp [P] at childRank
        change x < initial.indices 1605+initial.indices 1590 ∨
          initial.indices 1605+initial.indices 1590+39*P ≤ x at hs
        omega)
      rw [memRun]
      rw [memoryChild x (by rw [readyArena,readyFrontier];omega) (by rw [readyStack,readyCursor];omega),memoryReady]
    · intro i hi
      exact (indexFinal i (by omega)).trans ((childRun.index_frame i hi).trans ((indexChild i hi).trans (indexReady i (by omega) (by omega) (by omega))))
    · intro i hi
      exact (registerFinal i hi).trans ((childRun.register_frame i hi).trans ((registerChild i (by omega)).trans (registerReady i (by omega))))
  
  refine ⟨tCall+tChild+tReturn,final,run,?_⟩
  have returnDegree : current.indices 1620 ≤ P := by
    rw [childRun.completed.first_degree]
    have h := partial_first_natDegree_le (((highPart m f).natDegree+1)/2) (highPart m f) (highPart m g) inputChild.degree_order
    have hp : (highPart m f).natDegree ≤ P := by rw [highPart_natDegree];dsimp [P];omega
    exact h.trans hp
  have callBound : tCall ≤ 80*P+358 := by
    have h := input.second_count
    change initial.indices 1501 ≤ P at h
    omega
  have returnBound : tReturn ≤ 4*NLAToomRootExecution.rootClock radix P+44*(2*P-1)+114*P+341*Nat.clog 2 (B+1)+
      NLAPolynomialResultantLiftFactorMachine.liftClock m (f.natDegree-m) (current.indices 1620)+24*(2*P-1)+872 := costReturn
  have localClock := NLAPolynomialHalfGcdClockBounds.first_local_bound radix B P m (f.natDegree-m)
    (current.indices 1620) tCall tReturn (by dsimp [m];omega) (by dsimp [P];omega) returnDegree callBound returnBound
  change tChild ≤ timeBudget a at childCost
  have rankEq : a = NLAPolynomialHalfGcdContinuingState.firstRank f := by
    dsimp [a,m,P,NLAPolynomialHalfGcdContinuingState.firstRank]
    rw [highPart_natDegree]
    omega
  rw [rankEq] at childCost
  change tCall+tChild+tReturn ≤ timeBudget (NLAPolynomialHalfGcdContinuingState.firstRank f)+NLAPolynomialHalfGcdClockBounds.firstLocal radix B P
  omega

end NLAPolynomialHalfGcdTimedStopped
end
