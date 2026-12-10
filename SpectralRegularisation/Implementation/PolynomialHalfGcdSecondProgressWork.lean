module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdContinuingStateWork
public import SpectralRegularisation.Implementation.PolynomialHalfGcdGlobalAllocationWork
public import SpectralRegularisation.Implementation.PolynomialHalfGcdSourceParametersWork
public import SpectralRegularisation.Implementation.PolynomialHalfGcdDivisionSegmentWork
public import SpectralRegularisation.Implementation.PolynomialHalfGcdSecondChildRefinementWork
public import SpectralRegularisation.Implementation.PolynomialHalfGcdDivisionProgressWork

@[expose] public section

/-! Actual second-child entry in the continuing node. The proof-only structure
collects the ordinary inputs and saved data required by the checked second
return. Its construction executes the division and entry contracts and derives
the complete frame and allocation reserve; no prepared child state is supplied. -/

noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
namespace NLAPolynomialHalfGcdSecondProgress
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
open NLAPolynomialHalfGcdAlgebra NLAPolynomialHalfGcdBounds NLAPolynomialHalfGcdLeading NLAPolynomialHalfGcdLift
open NLAPolynomialHalfGcdProgram NLAPolynomialHalfGcdRunSpec NLAPolynomialHalfGcdContinuingState
open NLAPolynomialTransformScalarWriter (TransformWords)
open NLAPolynomialRemainderTrim (effectiveCount)
open NLAResultantScalarFactorMachine (word)

attribute [local irreducible] rootProgram address blockLengths

structure SecondChildData (radix B : ℕ) (f g C D : Polynomial ℂ) (shift : ℕ) (E : Transform ℂ)
    (initial child : MachineState) (values : List ℕ) (scalars : ℕ → ℝ) (ticks : ℕ) : Prop where
  execution : execute (rootProgram radix) ticks initial = some child
  alignment : C=(act (firstPrefix f g) f g).1 ∧ D=(act (firstPrefix f g) f g).2 ∧
    shift=2*((f.natDegree+1)/2)-D.natDegree ∧ E=compose (step (C/D)) (firstPrefix f g)
  input : NodeInputs radix B (highPart shift D) (highPart shift (C%D)) child
  rank : (highPart shift D).natDegree  <  f.natDegree
  arena : child.indices 1600 = initial.indices 1600
  cursor : child.indices 1590 = initial.indices 1590+39
  stack : child.indices 1605 = initial.indices 1605
  frontier_mono : initial.indices 1601  ≤  child.indices 1601
  reserve : child.indices 1601+(10000*(radix+1))*((highPart shift D).natDegree+1)^2+
    (84+804*radix)*(f.natDegree+1)  ≤  initial.indices 1601+(10000*(radix+1))*(f.natDegree+1)^2
  length : values.length=31
  bound : ∀ q∈values,q ≤ B
  parent_count : values.getD 0 0=f.natDegree+1
  remainder_count : values.getD 1 0=effectiveCount (C%D)
  stage : values.getD 6 0=2
  cut : values.getD 15 0=(f.natDegree+1)/2
  saved_shift : values.getD 28 0=shift
  saved_degree : values.getD 12 0=D.natDegree
  alpha : Complex.mk (scalars 6) (scalars 7)=D.leadingCoeff
  weight : Complex.mk (scalars 0) (scalars 1)=
    NLAPolynomialResultantPrefix.prefixWeight ((f.natDegree+1)/2+(f.natDegree-(f.natDegree+1)/2+1)/2) f g*
      ((-1)^(C.natDegree*D.natDegree)*D.leadingCoeff^C.natDegree/C.leadingCoeff^D.natDegree)
  naturals : ∀ i < 31,child.memory (child.indices 1605+(child.indices 1590-39)+i)=(values.getD i 0:ℝ)
  scalar_words : ∀ i < 8,child.memory (child.indices 1605+child.indices 1590-8+i)=scalars i
  first_before : values.getD 2 0+2*(f.natDegree+1) ≤ child.indices 1601
  second_before : values.getD 3 0+2*effectiveCount (C%D) ≤ child.indices 1601
  first_words : ∀ i < f.natDegree+1,readComplex child.memory (child.indices 1600+values.getD 2 0) i=D.coeff i
  second_words : ∀ i < effectiveCount (C%D),readComplex child.memory (child.indices 1600+values.getD 3 0) i=(C%D).coeff i
  er_count : values.getD 23 0=f.natDegree+1
  er_before : values.getD 22 0+8*(f.natDegree+1) ≤ child.indices 1601
  er_words : TransformWords child.memory (child.indices 1600+values.getD 22 0) (f.natDegree+1) E
  er_support : ∀ r < 4,(NLAPolynomialMatrixJoin.entry E r).degree < ((f.natDegree+1:ℕ):WithBot ℕ)
  er_parity : values.getD 16 0 ≤ 1
  er_determinant : determinant E=Polynomial.C ((-1:ℂ)^(values.getD 16 0))
  memory_frame : ∀ x,(x < initial.indices 1600+initial.indices 1601 ∨ initial.indices 1600+child.indices 1601 ≤ x) →
    (x < initial.indices 1605+initial.indices 1590 ∨ initial.indices 1605+initial.indices 1590+39*(f.natDegree+1) ≤ x) →
    child.memory x=initial.memory x
  index_frame : ∀ i,1700 ≤ i → child.indices i=initial.indices i
  register_frame : ∀ i,54 ≤ i → child.registers i=initial.registers i

theorem second_child_data (radix B : ℕ) (hk : 2  ≤  radix) (f g : Polynomial ℂ)
    (initial middle divided : MachineState) (firstTicks divTicks : ℕ)
    (input : NodeInputs radix B f g initial)
    (progress : NLAPolynomialHalfGcdDivisionProgress.Divided radix B f g initial middle divided firstTicks divTicks)
    (hn : 0  <  f.natDegree)
    (hContinue : ¬((act (firstPrefix f g) f g).2 = 0 ∨
      (act (firstPrefix f g) f g).2.natDegree  <  (f.natDegree+1)/2)) :
    let R := firstPrefix f g
    let C := (act R f g).1
    let D := (act R f g).2
    let shift := 2*((f.natDegree+1)/2)-D.natDegree
    let E := compose (step (C/D)) R
    ∃ ticks child values scalars, SecondChildData radix B f g C D shift E initial child values scalars ticks := by
  classical
  dsimp only
  let P := f.natDegree+1
  let m := P/2
  let big := m+(f.natDegree-m+1)/2
  let R := firstPrefix f g
  let C := (act R f g).1
  let D := (act R f g).2
  let shift := 2*m-D.natDegree
  let N := D.natDegree+1-shift
  let M := effectiveCount (C%D)-shift
  let E := compose (step (C/D)) R
  let W := P+divided.indices 1525
  let stride := (4+67*radix)*W
  let erRel := divided.indices 1601+2+14*W+8*stride
  let stageF := erRel+8*P
  let childF := stageF+2*(N+M)
  have degrees := NLAPolynomialHalfGcdSourceParameters.continuing_degrees f g input.first_nonzero input.degree_order hn hContinue
  change C  ≠  0 ∧ D  ≠  0 ∧ m  ≤  D.natDegree ∧ D.natDegree  <  big ∧ big  ≤  C.natDegree ∧
    C.natDegree  ≤  f.natDegree ∧ D.natDegree  <  C.natDegree ∧ C.natDegree+1  ≤  P ∧ D.natDegree+1  ≤  P at degrees
  obtain ⟨hC,hD,dLower,dUpper,cLower,cUpper,strictOrder,cBound,dBound⟩ := degrees
  have cuts := NLAPolynomialHalfGcdSourceParameters.cut_bounds f.natDegree hn
  change 0  <  m ∧ m  ≤  f.natDegree ∧ m  ≤  big ∧ big  ≤  2*m ∧ big  ≤  f.natDegree at cuts
  have sizes := NLAPolynomialHalfGcdSourceParameters.continuing_child_sizes f.natDegree D.natDegree hn dLower dUpper
  change 0  <  firstRank f ∧ firstRank f  <  P ∧ 0  <  N ∧ N  <  firstRank f ∧ firstRank f+N  ≤  P ∧
    shift  ≤  D.natDegree ∧ N  ≤  P at sizes
  obtain ⟨aPos,aLt,nPos,nLt,sum,shiftLe,nBound⟩ := sizes
  have pPos : 0  <  P := by dsimp [P];omega
  have remCount : effectiveCount (C%D)  ≤  D.natDegree := by
    exact NLAPolynomialHalfGcdSourceParameters.effective_remainder_le C D hD
  have mBound : M  ≤  N := by dsimp [M,N];omega
  have childCount : (highPart shift D).natDegree+1 = N := by rw [highPart_natDegree];dsimp [N];omega
  have entryBound : childF  ≤  divided.indices 1601+(244+2680*radix)*P := by
    have hm := NLAPolynomialHalfGcdAllocationBudget.matrix_space radix P (divided.indices 1525) pPos progress.capacity_bound
    have hp : 2*(N+M)  ≤  4*P := by omega
    calc
      childF = divided.indices 1601+(2+14*(P+divided.indices 1525)+8*((4+67*radix)*(P+divided.indices 1525))+8*P)+2*(N+M) := by
        dsimp [childF,stageF,erRel,stride,W];omega
      _  ≤  divided.indices 1601+(240+2680*radix)*P+4*P := Nat.add_le_add (Nat.add_le_add_left hm _) hp
      _ = divided.indices 1601+(244+2680*radix)*P := by ring
  have reserve := NLAPolynomialHalfGcdGlobalAllocation.second_child_reserve radix P (firstRank f) N
    (initial.indices 1601) (middle.indices 1601) (divided.indices 1601) childF aLt (nLt.trans aLt) sum
    progress.prior.frontier_bound progress.frontier_bound entryBound
  have rooms := NLAPolynomialHalfGcdGlobalAllocation.second_child_room radix P (firstRank f) N
    (initial.indices 1601) (middle.indices 1601) (divided.indices 1601) childF
    (initial.indices 1600) (initial.indices 1605) B aLt (nLt.trans aLt) sum
    progress.prior.frontier_bound progress.frontier_bound entryBound input.encoded_room input.arena_room
  have roomB : childF+(10000*(radix+1))*N^2  ≤  B := rooms.1
  have roomStack : divided.indices 1600+childF+(10000*(radix+1))*N^2  ≤  divided.indices 1605 := by
    rw [progress.arena,progress.stack];exact rooms.2
  have callStack : divided.indices 1600+stageF+2*(N+M)  ≤  divided.indices 1605+divided.indices 1590 := by
    change divided.indices 1600+(stageF+2*(N+M))+(10000*(radix+1))*N^2  ≤  divided.indices 1605 at roomStack
    omega
  have fullDBefore : divided.indices 1518+2*(D.natDegree+1)  ≤  divided.indices 1601 :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left 2 dBound) _).trans progress.second_buffer_before
  have dWords (i : ℕ) (hi : i  <  D.natDegree+1) :
      readComplex divided.memory (divided.indices 1600+divided.indices 1518) i = D.coeff i :=
    progress.second_words i (hi.trans_le dBound)
  have rWords (i : ℕ) (hi : i  <  effectiveCount (C%D)) :
      readComplex divided.memory (divided.indices 1600+divided.indices 1526) i = (C%D).coeff i :=
    progress.remainder_words i (by rw [progress.remainder_count];exact hi)
  obtain ⟨tEntry,stage,child,entry,pcChild,inputChild,rankChild,boundValues,pcStage,ptrStage,countStage,frontStage,stageMetadata,
    matrixStage,supportStage,nChild,mChild,dRelChild,rRelChild,workChild,frontChild,cursorChild,arenaChild,stackChild,
    nonzeroChild,orderChild,natOrderChild,degreeDChild,degreeRChild,wordsDChild,wordsRChild,naturalsChild,scalarsChild,
    matrixChild,registerStage,registerOld,indexOld,memoryOld,costEntry⟩ :=
    NLAPolynomialHalfGcdSecondChildRefinement.prefix_matrix_second_entry radix big m B hk f g input.degree_order cuts.2.2.2.2
      divided progress.pc hD dLower progress.parent_count progress.cut progress.second_degree progress.second_count
      progress.remainder_count progress.root_count progress.root_support progress.root_words progress.root_before
      progress.quotient_degree progress.quotient_before progress.quotient_words fullDBefore
      (by
        change divided.indices 1526+2*effectiveCount (C%D) ≤ divided.indices 1601
        rw [←progress.remainder_count];exact progress.remainder_before) dWords rWords callStack
      (by
        change divided.indices 1600+stageF+2*(N+M)+(10000*(radix+1))*N^2 ≤ divided.indices 1605
        simpa only [childF,Nat.add_assoc] using roomStack) (by exact roomB) progress.metadata_bound
  change child.indices 1601 = childF at frontChild
  change stage.indices 1522 = erRel at ptrStage
  change stage.indices 1523 = P at countStage
  change stage.indices 1601 = stageF at frontStage
  have memoryFrame : ∀ x,(x < divided.indices 1600+divided.indices 1601 ∨ divided.indices 1600+childF ≤ x) →
      (x < divided.indices 1605+divided.indices 1590 ∨ divided.indices 1605+divided.indices 1590+39 ≤ x) →
      child.memory x = divided.memory x := by
    intro x hx hs
    apply memoryOld x ?_ hs
    change x < divided.indices 1600+divided.indices 1601 ∨ divided.indices 1600+stageF+2*(N+M) ≤ x
    simpa only [childF,Nat.add_assoc] using hx
  have divToChild : divided.indices 1601  ≤  childF := by dsimp [childF,stageF,erRel];omega
  have initialToDiv : initial.indices 1601  ≤  divided.indices 1601 := progress.prior.frontier_mono.trans progress.frontier_mono
  have oldMemory (x : ℕ) (hx : x  <  divided.indices 1600+divided.indices 1601) : child.memory x = divided.memory x := by
    apply memoryFrame x (Or.inl hx) (Or.inl ?_)
    have h : divided.indices 1600+divided.indices 1601  ≤  divided.indices 1605 := by
      change divided.indices 1600+childF+(10000*(radix+1))*N^2  ≤  divided.indices 1605 at roomStack
      omega
    omega
  have oldComplex (base count i : ℕ) (hi : i  <  count) (hEnd : base+2*count  ≤  divided.indices 1600+divided.indices 1601) :
      readComplex child.memory base i = readComplex divided.memory base i :=
    NLAPolynomialEuclideanMatrix.readComplex_before divided.memory child.memory base count _ i hi hEnd oldMemory
  let pv := NLAPolynomialSecondChildEntry.parentValue stage stageF shift (effectiveCount (C%D))
    (divided.indices 1518) (divided.indices 1526) m
  let values := List.ofFn (fun i : Fin 31 => pv i.val)
  let scalars := fun i => divided.registers (32+i)
  have get (i : ℕ) (hi : i  <  31) : values.getD i 0 = pv i := by
    have h : i  <  values.length := by simpa [values] using hi
    rw [List.getD_eq_getElem _ 0 h,List.getElem_ofFn]
  have hLength : values.length = 31 := List.length_ofFn
  have hBound : ∀ q ∈ values,q  ≤  B := by
    intro q hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    exact boundValues i.val i.isLt
  have valueParent : values.getD 0 0 = P := by
    rw [get 0 (by decide)]
    change stage.indices 1500 = P
    exact (stageMetadata 0 (by decide) (by decide) (by decide)).trans progress.parent_count
  have valueD : values.getD 2 0 = divided.indices 1518 := by rw [get 2 (by decide)];rfl
  have valueR : values.getD 3 0 = divided.indices 1526 := by rw [get 3 (by decide)];rfl
  have valueER : values.getD 22 0 = erRel := by rw [get 22 (by decide)];exact ptrStage
  have valueCount : values.getD 23 0 = P := by rw [get 23 (by decide)];exact countStage
  have valueParity : values.getD 16 0 = divided.indices 1516 := by
    rw [get 16 (by decide)]
    exact stageMetadata 16 (by decide) (by decide) (by decide)
  have callFirst := NLAScalarTrialSelector.execute_trans _ firstTicks divTicks initial middle divided progress.prior.execution progress.execution
  have execution := NLAScalarTrialSelector.execute_trans _ (firstTicks+divTicks) tEntry initial divided child callFirst entry
  refine ⟨firstTicks+divTicks+tEntry,child,values,scalars,{
    execution := execution,alignment := ⟨rfl,rfl,rfl,rfl⟩,input := inputChild,rank := rankChild,
    arena := arenaChild.trans progress.arena,cursor := ?_,stack := stackChild.trans progress.stack,
    frontier_mono := ?_,reserve := ?_,length := hLength,bound := hBound,parent_count := valueParent,
    remainder_count := ?_,stage := ?_,cut := ?_,saved_shift := ?_,saved_degree := ?_,alpha := ?_,weight := ?_,
    naturals := ?_,scalar_words := ?_,first_before := ?_,second_before := ?_,first_words := ?_,second_words := ?_,
    er_count := valueCount,er_before := ?_,er_words := ?_,er_support := supportStage,er_parity := ?_,er_determinant := ?_,
    memory_frame := ?_,index_frame := ?_,register_frame := ?_ }⟩
  · rw [cursorChild,progress.cursor]
  · rw [frontChild];exact initialToDiv.trans divToChild
  · rw [frontChild,childCount];exact reserve
  · rw [get 1 (by decide)];rfl
  · rw [get 6 (by decide)];rfl
  · rw [get 15 (by decide)];rfl
  · rw [get 28 (by decide)];rfl
  · rw [get 12 (by decide)]
    exact (stageMetadata 12 (by decide) (by decide) (by decide)).trans progress.second_degree
  · change word divided 38 39 = D.leadingCoeff
    exact progress.second_leading
  · exact progress.weight
  · intro i hi
    rw [stackChild,cursorChild,show divided.indices 1590+39-39 = divided.indices 1590 by omega,get i hi]
    exact naturalsChild i hi
  · intro i hi
    rw [stackChild,cursorChild]
    have addr : divided.indices 1605+(divided.indices 1590+39)-8+i = divided.indices 1605+divided.indices 1590+31+i := by omega
    rw [addr]
    exact scalarsChild i hi
  · rw [valueD,frontChild];exact progress.second_buffer_before.trans divToChild
  · rw [valueR,frontChild]
    have h := progress.remainder_before
    rw [progress.remainder_count] at h
    exact h.trans divToChild
  · intro i hi
    rw [arenaChild,valueD,oldComplex _ P i hi (by have h := progress.second_buffer_before;omega)]
    exact progress.second_words i hi
  · intro i hi
    rw [arenaChild,valueR]
    rw [oldComplex _ (effectiveCount (C%D)) i hi (by
      have h := progress.remainder_before
      rw [progress.remainder_count] at h
      simpa only [Nat.add_assoc] using Nat.add_le_add_left h (divided.indices 1600))]
    exact rWords i hi
  · rw [valueER,frontChild];dsimp [childF,stageF];omega
  · rw [arenaChild,valueER];exact matrixChild
  · rw [valueParity];exact progress.parity
  · rw [valueParity];exact progress.determinant
  · intro x hx hs
    have hA := progress.arena
    have hS := progress.stack
    have hC := progress.cursor
    have outer : x  <  divided.indices 1600+divided.indices 1601 ∨ divided.indices 1600+childF  ≤  x := by
      rw [hA,←frontChild]
      exact hx.imp (fun h => h.trans_le (Nat.add_le_add_left initialToDiv _)) id
    have parent : x  <  divided.indices 1605+divided.indices 1590 ∨ divided.indices 1605+divided.indices 1590+39  ≤  x := by
      rw [hS,hC]
      exact hs.imp id (by omega)
    rw [memoryFrame x outer parent]
    exact progress.memory_frame x (hx.imp id (by rw [frontChild] at *;omega)) hs
  · intro i hi
    exact (indexOld i hi).trans (progress.index_frame i hi)
  · intro i hi
    exact (registerOld i (by omega)).trans (progress.register_frame i hi)

end NLAPolynomialHalfGcdSecondProgress
end
