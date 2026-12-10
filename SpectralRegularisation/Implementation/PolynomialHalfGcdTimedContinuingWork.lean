module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdTimedFirstWork
public import SpectralRegularisation.Implementation.PolynomialHalfGcdTimedDivisionWork
public import SpectralRegularisation.Implementation.PolynomialHalfGcdTimedSecondWork
public import SpectralRegularisation.Implementation.PolynomialHalfGcdSecondReturnCompletionWork

@[expose] public section
/-! Retained actual call ledger for both children in the SAME controller.
No time-bound premise replaces a trace; all component traces are constructed. -/
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
namespace NLAPolynomialHalfGcdTimedContinuing
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
open NLAPolynomialHalfGcdProgram NLAPolynomialHalfGcdRunSpec NLAPolynomialHalfGcdContinuingState
open NLAPolynomialHalfGcdAlgebra NLAPolynomialHalfGcdBounds NLAPolynomialHalfGcdLeading NLAPolynomialHalfGcdLift
open NLAPolynomialTransformScalarWriter (TransformWords)
open NLAPolynomialRemainderTrim (effectiveCount)
attribute [local irreducible] rootProgram address blockLengths
theorem continuing_node_timed (radix B : ℕ) (timeBudget : ℕ → ℕ) (hk : 2 ≤ radix) (f g : Polynomial ℂ) (initial : MachineState)
    (input : NodeInputs radix B f g initial) (hg : g ≠ 0) (hn : 0 < f.natDegree)
    (induction : ∀ u v start,u.natDegree < f.natDegree → NodeInputs radix B u v start →
      ∃ ticks final,NodeRun radix B u v start ticks final ∧ ticks ≤ timeBudget (u.natDegree+1))
    (hContinue : ¬((act (firstPrefix f g) f g).2 = 0 ∨
      (act (firstPrefix f g) f g).2.natDegree < (f.natDegree+1)/2)) :
    let D := (act (firstPrefix f g) f g).2
    let shift := 2*((f.natDegree+1)/2)-D.natDegree
    ∃ ticks final,NodeRun radix B f g initial ticks final ∧
      ticks ≤ timeBudget (firstRank f)+timeBudget ((highPart shift D).natDegree+1)+
        NLAPolynomialHalfGcdClockBounds.nodeLocal radix B (f.natDegree+1) := by
  classical
  dsimp only
  let P := f.natDegree+1
  let m := P/2
  let big := m+(f.natDegree-m+1)/2
  let R := firstPrefix f g
  let C := (act R f g).1
  let D := (act R f g).2
  let shift := 2*m-D.natDegree
  let E := compose (step (C/D)) R
  let b := (highPart shift D).natDegree+1
  obtain ⟨tFirst,middle,first,firstClock⟩ := NLAPolynomialHalfGcdTimedFirst.continuing_state_timed radix B timeBudget hk f g initial input hg hn induction hContinue
  obtain ⟨tDivision,divided,division,divisionClock⟩ := NLAPolynomialHalfGcdTimedDivision.division_timed
    radix B hk f g initial middle tFirst input first hn hContinue
  obtain ⟨tEntry,child,values,scalars,data,entryClock⟩ := NLAPolynomialHalfGcdTimedSecond.second_child_timed
    radix B hk f g initial middle divided tFirst tDivision input division hn hContinue
  change NLAPolynomialHalfGcdSecondProgress.SecondChildData radix B f g C D shift E initial child values scalars tEntry at data
  obtain ⟨tChild,current,childRun,childClock⟩ := induction (highPart shift D) (highPart shift (C%D)) child data.rank data.input
  have currentArena : current.indices 1600 = child.indices 1600 := childRun.completed.arena
  have currentStack : current.indices 1605 = child.indices 1605 := childRun.completed.stack
  have currentCursor : current.indices 1590 = child.indices 1590 := childRun.completed.cursor
  have mono : child.indices 1601 ≤ current.indices 1601 := childRun.completed.frontier_mono
  have oldMemory (x : ℕ) (hx : x < child.indices 1600+child.indices 1601) : current.memory x = child.memory x :=
    NLAPolynomialHalfGcdRunFrame.before_frontier radix B _ _ _ _ _ childRun x hx
  have oldComplex (base count i : ℕ) (hi : i < count) (hEnd : base+2*count ≤ child.indices 1600+child.indices 1601) :
      readComplex current.memory base i = readComplex child.memory base i :=
    NLAPolynomialEuclideanMatrix.readComplex_before child.memory current.memory base count _ i hi hEnd oldMemory
  have keepStack (i : ℕ) (hi : i < 39) :
      current.memory (initial.indices 1605+initial.indices 1590+i) = child.memory (initial.indices 1605+initial.indices 1590+i) := by
    apply NLAPolynomialHalfGcdRunFrame.ancestor_stack radix B _ _ _ _ _ childRun
    · rw [data.stack];omega
    · rw [data.stack,data.cursor];omega
  have naturalWords : ∀ i < 31,current.memory (current.indices 1605+(current.indices 1590-39)+i) = (values.getD i 0 : ℝ) := by
    intro i hi
    rw [currentStack,currentCursor,data.stack,data.cursor]
    have addr : initial.indices 1605+(initial.indices 1590+39-39)+i = initial.indices 1605+initial.indices 1590+i := by omega
    rw [addr,keepStack i (by omega)]
    have h := data.naturals i hi
    rw [data.stack,data.cursor,addr] at h
    exact h
  have scalarWords : ∀ i < 8,current.memory (current.indices 1605+current.indices 1590-8+i) = scalars i := by
    intro i hi
    rw [currentStack,currentCursor,data.stack,data.cursor]
    have addr : initial.indices 1605+(initial.indices 1590+39)-8+i = initial.indices 1605+initial.indices 1590+(31+i) := by omega
    rw [addr,keepStack (31+i) (by omega)]
    have h := data.scalar_words i hi
    rw [data.stack,data.cursor,addr] at h
    exact h
  have firstWords : ∀ i < P,readComplex current.memory (current.indices 1600+values.getD 2 0) i = D.coeff i := by
    intro i hi
    rw [currentArena,oldComplex _ P i hi (by have h := data.first_before;omega)]
    exact data.first_words i hi
  have secondWords : ∀ i < effectiveCount (C%D),
      readComplex current.memory (current.indices 1600+values.getD 3 0) i = (C%D).coeff i := by
    intro i hi
    rw [currentArena]
    rw [oldComplex _ (effectiveCount (C%D)) i hi (by
      simpa only [Nat.add_assoc] using Nat.add_le_add_left data.second_before (child.indices 1600))]
    exact data.second_words i hi
  have erWords : TransformWords current.memory (current.indices 1600+values.getD 22 0) P E := by
    rw [currentArena]
    obtain ⟨wa,wb,wc,wd⟩ := data.er_words
    refine ⟨?_,?_,?_,?_⟩
    · intro i hi
      rw [oldComplex _ P i hi (by have h := data.er_before;omega)]
      exact wa i hi
    · intro i hi
      rw [oldComplex _ P i hi (by have h := data.er_before;omega)]
      exact wb i hi
    · intro i hi
      rw [oldComplex _ P i hi (by have h := data.er_before;omega)]
      exact wc i hi
    · intro i hi
      rw [oldComplex _ P i hi (by have h := data.er_before;omega)]
      exact wd i hi
  have cuts := NLAPolynomialHalfGcdSourceParameters.cut_bounds f.natDegree hn
  change 0 < m ∧ m ≤ f.natDegree ∧ m ≤ big ∧ big ≤ 2*m ∧ big ≤ f.natDegree at cuts
  have degrees := NLAPolynomialHalfGcdSourceParameters.continuing_degrees f g input.first_nonzero input.degree_order hn hContinue
  have hD : D ≠ 0 := degrees.2.1
  have remCount : effectiveCount (C%D) ≤ P := by
    have h := NLAPolynomialHalfGcdSourceParameters.effective_remainder_le C D hD
    change effectiveCount (C%D) ≤ D.natDegree at h
    have hDUpper : D.natDegree+1 ≤ P := degrees.2.2.2.2.2.2.2.2
    omega
  obtain ⟨tReturn,final,returned,completed,frontFinal,memoryFinal,indexFinal,registerFinal,costReturn⟩ :=
    NLAPolynomialHalfGcdSecondReturnCompletion.second_return_completed radix big (effectiveCount (C%D)) B hk f g
      input.first_nonzero input.degree_order cuts.2.2.1 cuts.2.2.2.1 cuts.2.2.2.2 hContinue initial child current childRun.completed
      values scalars data.length data.bound data.parent_count data.remainder_count data.stage data.cut data.saved_shift
      data.saved_degree data.alpha data.weight remCount (NLAPolynomialRemainderTrim.effectiveCount_degree (C%D))
      (currentArena.trans data.arena) (currentCursor.trans data.cursor) (currentStack.trans data.stack)
      (data.frontier_mono.trans mono) naturalWords scalarWords (data.first_before.trans mono) (data.second_before.trans mono)
      firstWords secondWords data.er_count (data.er_before.trans mono) erWords data.er_support data.er_parity data.er_determinant
  have tailEq : 36*P+12*((4+67*radix)*P) = (84+804*radix)*P := by ring
  have front : final.indices 1601 = current.indices 1601+(84+804*radix)*P := by
    change final.indices 1601 = current.indices 1601+36*P+12*((4+67*radix)*P) at frontFinal
    rw [Nat.add_assoc,tailEq] at frontFinal
    exact frontFinal
  have bound : final.indices 1601 ≤ initial.indices 1601+(10000*(radix+1))*P^2 := by
    have childBound := childRun.frontier_bound
    have reserved := data.reserve
    change current.indices 1601 ≤ child.indices 1601+(10000*(radix+1))*b^2 at childBound
    change child.indices 1601+(10000*(radix+1))*b^2+(84+804*radix)*P ≤ initial.indices 1601+(10000*(radix+1))*P^2 at reserved
    omega
  have bLt : b < P := by dsimp [b,P];have h := data.rank;omega
  have initialCurrent : initial.indices 1601 ≤ current.indices 1601 := data.frontier_mono.trans mono
  have initialChild : initial.indices 1601 ≤ child.indices 1601 := data.frontier_mono
  have currentFinal : current.indices 1601 ≤ final.indices 1601 := by rw [front];omega
  have callChild := NLAScalarTrialSelector.execute_trans _ tEntry tChild initial child current data.execution childRun.execution
  have execution := NLAScalarTrialSelector.execute_trans _ (tEntry+tChild) tReturn initial current final callChild returned
  have run : NodeRun radix B f g initial (tEntry+tChild+tReturn) final := by
    refine {
      execution := execution,completed := completed,frontier_bound := bound,encoded_bound := bound.trans input.encoded_room,
      arena_bound := ?_,memory_frame := ?_,index_frame := ?_,register_frame := ?_ }
    · exact (Nat.add_le_add_left bound (initial.indices 1600)).trans (by simpa only [Nat.add_assoc] using input.arena_room)
    · intro x hx hs
      have mRet := memoryFinal x (by rw [currentArena,data.arena];omega)
      rw [mRet]
      have mChild := childRun.memory_frame x (by rw [data.arena];omega) (by
        rw [data.stack,data.cursor]
        change x < initial.indices 1605+(initial.indices 1590+39) ∨
          initial.indices 1605+(initial.indices 1590+39)+39*b ≤ x
        change x < initial.indices 1605+initial.indices 1590 ∨ initial.indices 1605+initial.indices 1590+39*P ≤ x at hs
        omega)
      rw [mChild]
      exact data.memory_frame x (hx.imp id (by omega)) hs
    · intro i hi
      exact (indexFinal i hi).trans ((childRun.index_frame i hi).trans (data.index_frame i hi))
    · intro i hi
      exact (registerFinal i hi).trans ((childRun.register_frame i hi).trans (data.register_frame i hi))
  
  refine ⟨tEntry+tChild+tReturn,final,run,?_⟩
  have dBound : D.natDegree ≤ P := by
    have h : D.natDegree+1 ≤ P := degrees.2.2.2.2.2.2.2.2
    omega
  have shiftBound : shift ≤ P := by
    have h := NLAPolynomialHalfGcdSourceParameters.continuing_child_sizes f.natDegree D.natDegree hn
      degrees.2.2.1 degrees.2.2.2.1
    have hs : shift ≤ D.natDegree := h.2.2.2.2.2.1
    exact hs.trans dBound
  have returnDegree : current.indices 1620 ≤ P := by
    rw [childRun.completed.first_degree]
    have h := partial_first_natDegree_le (((highPart shift D).natDegree+1)/2)
      (highPart shift D) (highPart shift (C%D)) data.input.degree_order
    have hp : (highPart shift D).natDegree ≤ P := by rw [highPart_natDegree];omega
    exact h.trans hp
  have returnClock := NLAPolynomialHalfGcdClockBounds.second_local_bound radix B P shift (D.natDegree-shift)
    (current.indices 1620) tReturn shiftBound (by omega) returnDegree costReturn
  change tFirst ≤ timeBudget (firstRank f)+NLAPolynomialHalfGcdClockBounds.firstLocal radix B P at firstClock
  change tDivision ≤ NLAPolynomialHalfGcdClockBounds.divisionLocal radix P at divisionClock
  change tEntry ≤ tFirst+tDivision+NLAPolynomialHalfGcdClockBounds.entryLocal radix P at entryClock
  change tChild ≤ timeBudget b at childClock
  change tEntry+tChild+tReturn ≤ timeBudget (firstRank f)+timeBudget b+NLAPolynomialHalfGcdClockBounds.nodeLocal radix B P
  unfold NLAPolynomialHalfGcdClockBounds.nodeLocal
  omega

end NLAPolynomialHalfGcdTimedContinuing
end
