module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdStoppedNodeRunWork
public import SpectralRegularisation.Implementation.PolynomialHalfGcdContinueReturnWork

@[expose] public section

/-! A derived actual state before the continuing parent's Euclidean division.
The prefix transform and size below describe ghost mathematical data, not
runtime primitives. The execution theorem invokes the actual smaller-degree
run and derives every coefficient/cache/frame promise of this state. -/

noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
namespace NLAPolynomialHalfGcdContinuingState
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
open NLAPolynomialHalfGcdProgram NLAPolynomialHalfGcdRunSpec NLAPolynomialHalfGcdNodeSpec
open NLAPolynomialHalfGcdBounds NLAPolynomialHalfGcdLeading NLAPolynomialHalfGcdLift NLAPolynomialHalfGcdAlgebra
open NLAPolynomialFirstChildEntry (parentMetadata)
open NLAPolynomialTransformScalarWriter (TransformWords)
open NLAResultantScalarFactorMachine (word)

attribute [local irreducible] rootProgram address blockLengths

def firstPrefix (f g : Polynomial ℂ) : Transform ℂ :=
  partialTransform ((f.natDegree+1)/2+(f.natDegree-(f.natDegree+1)/2+1)/2) f g

def firstRank (f : Polynomial ℂ) : ℕ := f.natDegree+1-(f.natDegree+1)/2

structure Continued (radix B : ℕ) (f g : Polynomial ℂ) (initial final : MachineState) (ticks : ℕ) : Prop where
  execution : execute (rootProgram radix) ticks initial = some final
  pc : final.pc = address radix 12
  arena : final.indices 1600 = initial.indices 1600
  cursor : final.indices 1590 = initial.indices 1590
  stack : final.indices 1605 = initial.indices 1605
  frontier_mono : initial.indices 1601 ≤ final.indices 1601
  frontier_bound : final.indices 1601 ≤ initial.indices 1601+(10000*(radix+1))*(firstRank f)^2+(32+268*radix)*(f.natDegree+1)
  encoded_bound : final.indices 1601 ≤ B
  arena_bound : initial.indices 1600+final.indices 1601 ≤ initial.indices 1605
  parent_count : final.indices 1500 = f.natDegree+1
  cut : final.indices 1515 = (f.natDegree+1)/2
  work_count : final.indices 1519 = 2*(f.natDegree+1)-1
  first_nonzero : (act (firstPrefix f g) f g).1 ≠ 0
  second_nonzero : (act (firstPrefix f g) f g).2 ≠ 0
  degree_order : (act (firstPrefix f g) f g).2.natDegree ≤ (act (firstPrefix f g) f g).1.natDegree
  first_degree : final.indices 1511 = (act (firstPrefix f g) f g).1.natDegree
  second_degree : final.indices 1512 = (act (firstPrefix f g) f g).2.natDegree
  first_count : final.indices 1513 = (act (firstPrefix f g) f g).1.natDegree+1
  second_count : final.indices 1514 = (act (firstPrefix f g) f g).2.natDegree+1
  first_cache : final.indices 1130 = (act (firstPrefix f g) f g).1.natDegree
  second_cache : final.indices 1131 = (act (firstPrefix f g) f g).2.natDegree
  first_leading : word final 36 37 = (act (firstPrefix f g) f g).1.leadingCoeff
  second_leading : word final 38 39 = (act (firstPrefix f g) f g).2.leadingCoeff
  first_words : ∀ i < 2*(f.natDegree+1)-1, readComplex final.memory (final.indices 1600+final.indices 1517) i = (act (firstPrefix f g) f g).1.coeff i
  second_words : ∀ i < 2*(f.natDegree+1)-1, readComplex final.memory (final.indices 1600+final.indices 1518) i = (act (firstPrefix f g) f g).2.coeff i
  first_buffer_before : final.indices 1517+2*(2*(f.natDegree+1)-1) ≤ final.indices 1601
  second_buffer_before : final.indices 1518+2*(2*(f.natDegree+1)-1) ≤ final.indices 1601
  first_before : final.indices 1517+2*final.indices 1513 ≤ final.indices 1601
  second_before : final.indices 1518+2*final.indices 1514 ≤ final.indices 1601
  root_positive : 0 < final.indices 1609
  root_count : final.indices 1609 ≤ f.natDegree+1
  root_before : final.indices 1608+8*final.indices 1609 ≤ final.indices 1601
  root_words : TransformWords final.memory (final.indices 1600+final.indices 1608) (final.indices 1609) (firstPrefix f g)
  root_support : ∀ r < 4, (NLAPolynomialMatrixJoin.entry (firstPrefix f g) r).degree < (final.indices 1609 : WithBot ℕ)
  weight : word final 32 33 = NLAPolynomialResultantPrefix.prefixWeight ((f.natDegree+1)/2+(f.natDegree-(f.natDegree+1)/2+1)/2) f g
  parity : final.indices 1621 ≤ 1
  determinant : determinant (firstPrefix f g) = Polynomial.C ((-1:ℂ)^(final.indices 1621))
  metadata_bound : ∀ i < 31, final.indices (1500+i) ≤ B
  memory_frame : ∀ x, (x < initial.indices 1600+initial.indices 1601 ∨ initial.indices 1600+final.indices 1601 ≤ x) →
    (x < initial.indices 1605+initial.indices 1590 ∨ initial.indices 1605+initial.indices 1590+39*(f.natDegree+1) ≤ x) → final.memory x = initial.memory x
  index_frame : ∀ i, 1700 ≤ i → final.indices i = initial.indices i
  register_frame : ∀ i, 54 ≤ i → final.registers i = initial.registers i

theorem continuing_state (radix B : ℕ) (hk : 2 ≤ radix) (f g : Polynomial ℂ) (initial : MachineState)
    (input : NodeInputs radix B f g initial) (hg : g ≠ 0) (hNonconstant : 0 < f.natDegree)
    (induction : ∀ u v start, u.natDegree < f.natDegree → NodeInputs radix B u v start →
      ∃ ticks final, NodeRun radix B u v start ticks final)
    (hContinue : ¬((act (firstPrefix f g) f g).2 = 0 ∨
      (act (firstPrefix f g) f g).2.natDegree < (f.natDegree+1)/2)) :
    ∃ ticks final, Continued radix B f g initial final ticks := by
  let P := f.natDegree+1
  let m := P/2
  let a := (highPart m f).natDegree+1
  let C := 10000*(radix+1)
  let stride := (4+67*radix)*P
  obtain ⟨tCall,ready,childInitial,call,inputReady,countReady,degreeReady,memoryReady,indexReady,registerReady,
    weightReady,leadingReady,inputChild,rankChild,cursorChild,arenaChild,stackChild,frontierChild,
    boundFrame,naturalFrame,scalarFrame,memoryChild,indexChild,registerChild,costCall⟩ :=
    NLAPolynomialHalfGcdRawFirstCall.raw_first_call radix B f g initial input hg hNonconstant
  obtain ⟨tChild,current,childRun⟩ := induction (highPart m f) (highPart m g) childInitial rankChild inputChild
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
  let c := (f.natDegree-m+1)/2
  let R := partialTransform (m+c) f g
  let polyC := (act R f g).1
  let polyD := (act R f g).2
  change ¬(polyD = 0 ∨ polyD.natDegree < m) at hContinue
  obtain ⟨tReturn,final,returned,pcFinal,frontierFinal,arenaFinal,stackFinal,cursorFinal,parentN,secondN,cutFinal,
    cRel,dRel,workCount,cDegree,dDegree,cCount,dCount,cacheC,cacheD,ptrFinal,lenFinal,parityEq,parityBound,
    copyParityBound,oneFinal,flagFinal,parentFields,weightFinal,leadingC,leadingD,cWords,dWords,matrixWords,matrixSupport,
    memoryFinal,indexFinal,registerFinal,costReturn⟩ :=
    NLAPolynomialHalfGcdContinueReturn.first_continue_return radix (ready.indices 1501) B hk f g input.first_nonzero hNonconstant
      input.degree_order inputReady.second_count inputReady.second_support childInitial current childRun.completed
      values scalars hLength hBound hParent hSecond hStage hShift hDegree leadingReady weightReady
      (by rw [currentCursor];omega) naturals scalarWords fBefore gBefore fWords gWords hContinue
  have callChild := NLAScalarTrialSelector.execute_trans _ tCall tChild initial childInitial current call childRun.execution
  have execution := NLAScalarTrialSelector.execute_trans _ (tCall+tChild) tReturn initial current final callChild returned
  have childRank : a < P := by
    change (highPart m f).natDegree+1 < f.natDegree+1
    have h : (highPart m f).natDegree < f.natDegree := rankChild
    omega
  have rankEq : a = firstRank f := by
    change (highPart m f).natDegree+1 = P-m
    rw [highPart_natDegree]
    dsimp [m,P]
    omega
  let prep := 2*((P-m)+(ready.indices 1501-m))
  let ret := 12*P+4*stride
  have prepBound : prep ≤ 4*P := by dsimp [prep];omega
  have localBound : prep+ret ≤ (32+268*radix)*P := by
    calc
      prep+ret ≤ 4*P+(12*P+4*((4+67*radix)*P)) := Nat.add_le_add_right prepBound _
      _ = (32+268*radix)*P := by ring
  have cover : 32+268*radix ≤ C := by dsimp [C];omega
  have budget : prep+C*a^2+ret ≤ C*P^2 := by
    have h := NLAPolynomialRecursionBudget.accumulated_arena_budget C P a 0 (prep+ret) (C*a^2) 0 childRank
      (by dsimp [P];omega) (by omega) (localBound.trans (Nat.mul_le_mul_right P cover)) le_rfl (by simp)
    omega
  have childFrontier := childRun.frontier_bound
  change current.indices 1601 ≤ childInitial.indices 1601+C*a^2 at childFrontier
  have fFinal : final.indices 1601 = current.indices 1601+ret := by simpa only [ret,stride,P,Nat.add_assoc] using frontierFinal
  have fChild : childInitial.indices 1601 = ready.indices 1601+prep := frontierChild
  have detailed : final.indices 1601 ≤ initial.indices 1601+C*a^2+(32+268*radix)*P := by rw [readyFrontier] at fChild;omega
  have frontier : final.indices 1601 ≤ initial.indices 1601+C*P^2 := by rw [readyFrontier] at fChild;omega
  have encoded : final.indices 1601 ≤ B := frontier.trans input.encoded_room
  have arenaBound : initial.indices 1600+final.indices 1601 ≤ initial.indices 1605 :=
    (Nat.add_le_add_left frontier (initial.indices 1600)).trans (by simpa only [Nat.add_assoc] using input.arena_room)
  have dNonzero : polyD ≠ 0 := by intro h;exact hContinue (Or.inl h)
  have level : m+c ≤ f.natDegree := by dsimp [m,c,P];omega
  have dUpper : polyD.natDegree < m+c := (partialTransform_stops (m+c) f g).resolve_left dNonzero
  have cLower : m+c ≤ polyC.natDegree := partial_first_natDegree_ge (m+c) f g level
  have cSize : polyC.natDegree+1 ≤ P := by
    have h : polyC.natDegree ≤ f.natDegree := partial_first_natDegree_le (m+c) f g input.degree_order
    exact Nat.add_le_add_right h 1
  have dSize : polyD.natDegree+1 ≤ P := Nat.add_le_add_right (dUpper.le.trans level) 1
  have cCap : final.indices 1513 ≤ P := cCount.trans_le cSize
  have dCap : final.indices 1514 ≤ P := dCount.trans_le dSize
  have strideLarge : 2*P ≤ stride := Nat.mul_le_mul_right P (by omega)
  have cBeforeFinal : final.indices 1517+2*final.indices 1513 ≤ final.indices 1601 := by rw [cRel,fFinal];dsimp [ret];omega
  have dBeforeFinal : final.indices 1518+2*final.indices 1514 ≤ final.indices 1601 := by rw [dRel,fFinal];dsimp [ret,stride];omega
  have cBufferBefore : final.indices 1517+2*(2*P-1) ≤ final.indices 1601 := by
    rw [cRel,fFinal]
    dsimp [ret]
    omega
  have dBufferBefore : final.indices 1518+2*(2*P-1) ≤ final.indices 1601 := by
    rw [dRel,fFinal]
    change current.indices 1601+12*P+2*stride+2*(2*P-1) ≤ current.indices 1601+(12*P+4*stride)
    omega
  have finalArena : final.indices 1600 = initial.indices 1600 := arenaFinal.trans (currentArena.trans readyArena)
  have finalCursor : final.indices 1590 = initial.indices 1590 := by rw [cursorFinal,currentCursor,readyCursor];omega
  have finalStack : final.indices 1605 = initial.indices 1605 := stackFinal.trans (currentStack.trans readyStack)
  have pBound : P ≤ B := by
    have h := input.first_before
    have e := input.encoded_room
    change initial.indices 1502+2*P ≤ initial.indices 1601 at h
    omega
  have bOne : 1 ≤ B := by dsimp [P] at pBound;omega
  have workBound : 2*P-1 ≤ final.indices 1601 := by rw [fFinal];dsimp [ret];omega
  have metadata (i : ℕ) (hi : i < 31) : final.indices (1500+i) ≤ B := by
    by_cases h11 : i = 11
    · subst i;change final.indices 1511 ≤ B;rw [cDegree];omega
    by_cases h12 : i = 12
    · subst i;change final.indices 1512 ≤ B;rw [dDegree];omega
    by_cases h13 : i = 13
    · subst i;change final.indices 1513 ≤ B;exact cCap.trans pBound
    by_cases h14 : i = 14
    · subst i;change final.indices 1514 ≤ B;exact dCap.trans pBound
    by_cases h16 : i = 16
    · subst i;change final.indices 1516 ≤ B;exact copyParityBound.trans bOne
    by_cases h17 : i = 17
    · subst i;change final.indices 1517 ≤ B;omega
    by_cases h18 : i = 18
    · subst i;change final.indices 1518 ≤ B;omega
    by_cases h19 : i = 19
    · subst i;change final.indices 1519 ≤ B;rw [workCount];exact workBound.trans encoded
    by_cases h20 : i = 20
    · subst i;change final.indices 1520 ≤ B;rw [oneFinal];exact bOne
    by_cases h21 : i = 21
    · subst i;change final.indices 1521 ≤ B;rw [flagFinal];exact bOne
    rw [parentFields i hi h11 h12 h13 h14 h16 h17 h18 h19 h20 h21,get i hi]
    exact boundFrame i hi
  have highEq : partialTransform (((highPart m f).natDegree+1)/2) (highPart m f) (highPart m g) = R := by
    simpa only [highPart_natDegree] using
      (NLAPolynomialHalfGcdChildSemantics.completed_high_child_fields radix m f g input.first_nonzero
        (by dsimp [m,P];omega) input.degree_order childInitial current childRun.completed).1
  refine ⟨tCall+tChild+tReturn,final,{
    execution := execution
    pc := pcFinal
    arena := finalArena
    cursor := finalCursor
    stack := finalStack
    frontier_mono := ?_
    frontier_bound := ?_
    encoded_bound := encoded
    arena_bound := arenaBound
    parent_count := parentN
    cut := cutFinal
    work_count := workCount
    first_nonzero := partial_first_ne_zero (m+c) f g input.first_nonzero
    second_nonzero := dNonzero
    degree_order := by change polyD.natDegree ≤ polyC.natDegree;omega
    first_degree := cDegree
    second_degree := dDegree
    first_count := cCount
    second_count := dCount
    first_cache := cacheC
    second_cache := cacheD
    first_leading := leadingC
    second_leading := leadingD
    first_words := cWords
    second_words := dWords
    first_buffer_before := cBufferBefore
    second_buffer_before := dBufferBefore
    first_before := cBeforeFinal
    second_before := dBeforeFinal
    root_positive := ?_
    root_count := ?_
    root_before := ?_
    root_words := matrixWords
    root_support := matrixSupport
    weight := weightFinal
    parity := parityBound
    determinant := ?_
    metadata_bound := metadata
    memory_frame := ?_
    index_frame := ?_
    register_frame := ?_ }⟩
  · rw [←readyFrontier]
    have h:=childRun.completed.frontier_mono
    rw [fFinal]
    omega
  · rw [←rankEq]
    exact detailed
  · rw [lenFinal]
    exact childRun.completed.count_positive
  · rw [lenFinal]
    have h:=childRun.completed.count_le_rank
    change current.indices 1609 ≤ a at h
    exact h.trans childRank.le
  · rw [ptrFinal,lenFinal,fFinal]
    have h:=childRun.completed.matrix_before_frontier
    omega
  · change determinant R = Polynomial.C ((-1:ℂ)^(final.indices 1621))
    rw [parityEq,←highEq]
    exact childRun.completed.determinant.trans (congrArg Polynomial.C childRun.completed.determinant_sign)
  · intro x hx hs
    have currentBelowFinal : current.indices 1601 ≤ final.indices 1601 := by rw [fFinal];omega
    rw [memoryFinal x (by rw [currentArena,readyArena];omega)]
    rw [childRun.memory_frame x (by rw [arenaChild,readyArena];omega) (by
      rw [stackChild,readyStack,cursorChild,readyCursor]
      change x < initial.indices 1605+(initial.indices 1590+39) ∨ initial.indices 1605+(initial.indices 1590+39)+39*a ≤ x
      change x < initial.indices 1605+initial.indices 1590 ∨ initial.indices 1605+initial.indices 1590+39*P ≤ x at hs
      omega)]
    rw [memoryChild x (by rw [readyArena,readyFrontier];omega) (by rw [readyStack,readyCursor];omega),memoryReady]
  · intro i hi
    exact (indexFinal i (by omega)).trans ((childRun.index_frame i hi).trans ((indexChild i hi).trans (indexReady i (by omega) (by omega) (by omega))))
  · intro i hi
    exact (registerFinal i (by omega)).trans ((childRun.register_frame i hi).trans ((registerChild i (by omega)).trans (registerReady i (by omega))))

end NLAPolynomialHalfGcdContinuingState
end
