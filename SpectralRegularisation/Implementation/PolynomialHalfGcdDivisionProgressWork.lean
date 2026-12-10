module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdContinuingStateWork
public import SpectralRegularisation.Implementation.PolynomialHalfGcdGlobalAllocationWork
public import SpectralRegularisation.Implementation.PolynomialHalfGcdSourceParametersWork
public import SpectralRegularisation.Implementation.PolynomialHalfGcdDivisionSegmentWork

@[expose] public section

/-! Derived actual division state in the continuing branch. The preceding
state is itself the result of the actual first recursive call; all division
tables and all parameters used for the second call are computed, not inputs. -/

noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
namespace NLAPolynomialHalfGcdDivisionProgress
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
open NLAPolynomialHalfGcdProgram NLAPolynomialHalfGcdRunSpec NLAPolynomialHalfGcdContinuingState
open NLAPolynomialHalfGcdAlgebra NLAPolynomialHalfGcdBounds NLAPolynomialHalfGcdLeading NLAPolynomialHalfGcdLift
open NLAPolynomialTransformScalarWriter (TransformWords)
open NLAPolynomialRemainderTrim (effectiveCount)
open NLAResultantScalarFactorMachine (word)
attribute [local irreducible] rootProgram address blockLengths

structure Divided (radix B : ℕ) (f g : Polynomial ℂ)
    (initial middle final : MachineState) (firstTicks ticks : ℕ) : Prop where
  prior : Continued radix B f g initial middle firstTicks
  execution : execute (rootProgram radix) ticks middle = some final
  pc : final.pc=address radix 15
  arena : final.indices 1600=initial.indices 1600
  cursor : final.indices 1590=initial.indices 1590
  stack : final.indices 1605=initial.indices 1605
  frontier_mono : middle.indices 1601 ≤ final.indices 1601
  frontier_bound : final.indices 1601 ≤ middle.indices 1601+(48+268*radix)*(f.natDegree+1)
  capacity_positive : 0 < final.indices 1525
  capacity_bound : final.indices 1525 ≤ 4*(f.natDegree+1)
  parent_count : final.indices 1500=f.natDegree+1
  cut : final.indices 1515=(f.natDegree+1)/2
  second_degree : final.indices 1512=(act (firstPrefix f g) f g).2.natDegree
  second_count : final.indices 1514=(act (firstPrefix f g) f g).2.natDegree+1
  remainder_count : final.indices 1527=effectiveCount ((act (firstPrefix f g) f g).1%(act (firstPrefix f g) f g).2)
  remainder_degree : ((act (firstPrefix f g) f g).1%(act (firstPrefix f g) f g).2).degree < (final.indices 1527:WithBot ℕ)
  quotient_degree : ((act (firstPrefix f g) f g).1/(act (firstPrefix f g) f g).2).degree < (final.indices 1525:WithBot ℕ)
  quotient_before : final.indices 1524+2*final.indices 1525 ≤ final.indices 1601
  quotient_words : ∀ i < final.indices 1525,readComplex final.memory (final.indices 1600+final.indices 1524) i=
    ((act (firstPrefix f g) f g).1/(act (firstPrefix f g) f g).2).coeff i
  second_buffer_before : final.indices 1518+2*(f.natDegree+1) ≤ final.indices 1601
  second_words : ∀ i < f.natDegree+1,readComplex final.memory (final.indices 1600+final.indices 1518) i=
    (act (firstPrefix f g) f g).2.coeff i
  remainder_before : final.indices 1526+2*final.indices 1527 ≤ final.indices 1601
  remainder_words : ∀ i < final.indices 1527,readComplex final.memory (final.indices 1600+final.indices 1526) i=
    ((act (firstPrefix f g) f g).1%(act (firstPrefix f g) f g).2).coeff i
  root_count : final.indices 1609 ≤ f.natDegree+1
  root_before : final.indices 1608+8*final.indices 1609 ≤ final.indices 1601
  root_words : TransformWords final.memory (final.indices 1600+final.indices 1608) (final.indices 1609) (firstPrefix f g)
  root_support : ∀ r < 4,(NLAPolynomialMatrixJoin.entry (firstPrefix f g) r).degree < (final.indices 1609:WithBot ℕ)
  weight : word final 32 33=NLAPolynomialResultantPrefix.prefixWeight
    ((f.natDegree+1)/2+(f.natDegree-(f.natDegree+1)/2+1)/2) f g*
    ((-1)^((act (firstPrefix f g) f g).1.natDegree*(act (firstPrefix f g) f g).2.natDegree)*
      (act (firstPrefix f g) f g).2.leadingCoeff^(act (firstPrefix f g) f g).1.natDegree/
      (act (firstPrefix f g) f g).1.leadingCoeff^(act (firstPrefix f g) f g).2.natDegree)
  second_leading : word final 38 39=(act (firstPrefix f g) f g).2.leadingCoeff
  parity : final.indices 1516 ≤ 1
  determinant : determinant (compose (step ((act (firstPrefix f g) f g).1/(act (firstPrefix f g) f g).2)) (firstPrefix f g))=
    Polynomial.C ((-1:ℂ)^(final.indices 1516))
  metadata_bound : ∀ i < 31,final.indices (1500+i) ≤ B
  memory_frame : ∀ x,(x < initial.indices 1600+initial.indices 1601 ∨ initial.indices 1600+final.indices 1601 ≤ x) →
    (x < initial.indices 1605+initial.indices 1590 ∨ initial.indices 1605+initial.indices 1590+39*(f.natDegree+1) ≤ x) →
    final.memory x=initial.memory x
  index_frame : ∀ i,1700 ≤ i → final.indices i=initial.indices i
  register_frame : ∀ i,54 ≤ i → final.registers i=initial.registers i

theorem continuing_division (radix B : ℕ) (hk : 2 ≤ radix) (f g : Polynomial ℂ)
    (initial middle : MachineState) (firstTicks : ℕ)
    (input : NodeInputs radix B f g initial) (progress : Continued radix B f g initial middle firstTicks)
    (hn : 0 < f.natDegree)
    (hContinue : ¬((act (firstPrefix f g) f g).2=0 ∨ (act (firstPrefix f g) f g).2.natDegree < (f.natDegree+1)/2)) :
    ∃ ticks final,Divided radix B f g initial middle final firstTicks ticks := by
  classical
  let P:=f.natDegree+1
  let m:=P/2
  let R:=firstPrefix f g
  let C:=(act R f g).1
  let D:=(act R f g).2
  let N:=C.natDegree+1
  let M:=D.natDegree+1
  let L:=N-D.natDegree
  let Q:=NLATruncatedReciprocalMachine.workCapacity M L
  let newF:=middle.indices 1601+4*M+2*N+(10+67*radix)*Q
  have degrees:=NLAPolynomialHalfGcdSourceParameters.continuing_degrees f g input.first_nonzero input.degree_order hn hContinue
  change C ≠ 0 ∧ D ≠ 0 ∧ m ≤ D.natDegree ∧ D.natDegree < m+(f.natDegree-m+1)/2 ∧
    m+(f.natDegree-m+1)/2 ≤ C.natDegree ∧ C.natDegree ≤ f.natDegree ∧ D.natDegree < C.natDegree ∧
    C.natDegree+1 ≤ P ∧ D.natDegree+1 ≤ P at degrees
  obtain ⟨hC,hD,lower,upper,firstLower,firstUpper,strictOrder,nBound,mBound⟩:=degrees
  have nPos : 0 < N:=by dsimp [N];omega
  have pPos : 0 < P:=by dsimp [P];omega
  have degreeC : C.degree < (N:WithBot ℕ):=by rw [degree_eq_natDegree hC];exact_mod_cast (by dsimp [N];omega : C.natDegree < N)
  have firstBefore : middle.indices 1517+2*N ≤ middle.indices 1601:=by
    have h:=progress.first_before
    rw [progress.first_count] at h
    exact h
  have secondBefore : middle.indices 1518+2*M ≤ middle.indices 1601:=by
    have h:=progress.second_before
    rw [progress.second_count] at h
    exact h
  have wordsC (i : ℕ) (hi:i < N) : readComplex middle.memory (middle.indices 1600+middle.indices 1517) i=C.coeff i:=
    progress.first_words i (by have h : N ≤ P:=nBound;omega)
  have wordsD (i : ℕ) (hi:i < M) : readComplex middle.memory (middle.indices 1600+middle.indices 1518) i=D.coeff i:=
    progress.second_words i (by have h : M ≤ P:=mBound;omega)
  obtain ⟨ticks,final,run,pc,qRel,qCount,rRel,rCount,rBound,frontier,mp,lp,qPos,qUpper,rDegree,
    qWords,rWords,weight,parityEq,parityBound,paritySign,memory,metadata,registers,cost⟩:=
    NLAPolynomialHalfGcdDivisionSegment.division_weight_trim radix N (middle.indices 1600)
      (middle.indices 1517) (middle.indices 1518) (middle.indices 1601) hk C D hC hD progress.degree_order
      degreeC firstBefore secondBefore middle progress.pc progress.first_count progress.second_count rfl rfl rfl rfl
      progress.first_cache progress.second_cache progress.first_leading progress.second_leading progress.parity wordsC wordsD
  change final.indices 1601=newF at frontier
  change final.indices 1525=Q at qCount
  change final.indices 1524=middle.indices 1601+4*M+2*N+2*Q at qRel
  change final.indices 1526=middle.indices 1601+4*M at rRel
  have qBound : Q ≤ 4*P:=
    (NLAPolynomialHalfGcdSourceParameters.capacity_bound P M L Q pPos mBound (by dsimp [L,N];omega) qUpper).2
  have divBound : final.indices 1601 ≤ middle.indices 1601+(48+268*radix)*P:=by
    rw [frontier]
    simpa only [newF,Nat.add_assoc] using
      Nat.add_le_add_left (NLAPolynomialHalfGcdAllocationBudget.division_space radix P N M Q (by omega) mBound qBound) (middle.indices 1601)
  have mono : middle.indices 1601 ≤ final.indices 1601:=by rw [frontier];dsimp [newF];omega
  have old (i:ℕ) (hi:1500 ≤ i) (h16:i ≠ 1516) (h24:i ≠ 1524) (h25:i ≠ 1525) (h26:i ≠ 1526) (h27:i ≠ 1527)
      (h40:i ≠ 1540) (h41:i ≠ 1541) (h42:i ≠ 1542) (h43:i ≠ 1543) (h44:i ≠ 1544) (h45:i ≠ 1545) (h01:i ≠ 1601) :
      final.indices i=middle.indices i:=metadata i hi h16 h24 h25 h26 h27 h40 h41 h42 h43 h44 h45 h01
  have arena : final.indices 1600=middle.indices 1600:=old 1600 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have cursor : final.indices 1590=middle.indices 1590:=old 1590 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have stack : final.indices 1605=middle.indices 1605:=old 1605 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have rootPtr : final.indices 1608=middle.indices 1608:=old 1608 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have rootCount : final.indices 1609=middle.indices 1609:=old 1609 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have dPtr : final.indices 1518=middle.indices 1518:=old 1518 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have beforeMemory (x:ℕ) (hx:x < middle.indices 1600+middle.indices 1601) : final.memory x=middle.memory x:=memory x (Or.inl hx)
  have oldComplex (base count i:ℕ) (hi:i < count) (hb:base+2*count ≤ middle.indices 1600+middle.indices 1601) :
      readComplex final.memory base i=readComplex middle.memory base i:=
    NLAPolynomialEuclideanMatrix.readComplex_before middle.memory final.memory base count _ i hi hb beforeMemory
  have qBefore : final.indices 1524+2*final.indices 1525 ≤ final.indices 1601:=by
    rw [qRel,qCount,frontier]
    dsimp [newF]
    have h : 4*Q ≤ (10+67*radix)*Q:=Nat.mul_le_mul_right Q (by omega)
    omega
  have rBefore : final.indices 1526+2*final.indices 1527 ≤ final.indices 1601:=by
    rw [rRel,frontier]
    dsimp [newF]
    omega
  have secondBuffer : final.indices 1518+2*P ≤ final.indices 1601:=by
    have h:=progress.second_buffer_before
    rw [dPtr]
    omega
  have fBound : final.indices 1601 ≤ B:=by
    let shift:=2*m-D.natDegree
    let b:=D.natDegree+1-shift
    have sizes:=NLAPolynomialHalfGcdSourceParameters.continuing_child_sizes f.natDegree D.natDegree hn lower upper
    change 0 < firstRank f ∧ firstRank f < P ∧ 0 < b ∧ b < firstRank f ∧ firstRank f+b ≤ P ∧ shift ≤ D.natDegree ∧ b ≤ P at sizes
    have budget:=NLAPolynomialHalfGcdGlobalAllocation.second_child_room radix P (firstRank f) b
      (initial.indices 1601) (middle.indices 1601) (final.indices 1601) (final.indices 1601)
      (initial.indices 1600) (initial.indices 1605) B sizes.2.1 (sizes.2.2.2.1.trans sizes.2.1)
      sizes.2.2.2.2.1 progress.frontier_bound divBound (by omega) input.encoded_room input.arena_room
    omega
  have pBound : P ≤ B:=by
    have h:=input.encoded_room
    have cp : P ≤ (10000*(radix+1))*P^2:=by
      have hC : 1 ≤ 10000*(radix+1):=by omega
      have hP : P ≤ P^2:=by simpa only [pow_two] using Nat.le_mul_of_pos_right P pPos
      exact hP.trans (by simpa using Nat.mul_le_mul_right (P^2) hC)
    omega
  have metaBound (i:ℕ) (hi:i < 31) : final.indices (1500+i) ≤ B:=by
    by_cases h16:i=16
    · subst i;exact parityBound.trans (by omega)
    by_cases h24:i=24
    · subst i;change final.indices 1524 ≤ B;exact (by omega : final.indices 1524 ≤ final.indices 1601).trans fBound
    by_cases h25:i=25
    · subst i
      change final.indices 1525 ≤ B
      rw [qCount]
      have hq : Q ≤ newF:=by dsimp [newF];have h : Q ≤ (10+67*radix)*Q:=Nat.le_mul_of_pos_left Q (by omega);omega
      exact hq.trans (frontier.symm.le.trans fBound)
    by_cases h26:i=26
    · subst i;change final.indices 1526 ≤ B;exact (by omega : final.indices 1526 ≤ final.indices 1601).trans fBound
    by_cases h27:i=27
    · subst i;change final.indices 1527 ≤ B;exact (rBound.trans nBound).trans pBound
    rw [old (1500+i) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact progress.metadata_bound i hi
  refine ⟨ticks,final,{
    prior:=progress,execution:=run,pc:=pc,arena:=arena.trans progress.arena,cursor:=cursor.trans progress.cursor,
    stack:=stack.trans progress.stack,frontier_mono:=mono,frontier_bound:=divBound,
    capacity_positive:=by rw [qCount];exact qPos,
    capacity_bound:=by rw [qCount];exact qBound,
    parent_count:=?_,cut:=?_,second_degree:=?_,second_count:=?_,remainder_count:=rCount,remainder_degree:=rDegree,
    quotient_degree:=?_,quotient_before:=qBefore,quotient_words:=?_,second_buffer_before:=secondBuffer,second_words:=?_,
    remainder_before:=rBefore,remainder_words:=?_,root_count:=?_,root_before:=?_,root_words:=?_,root_support:=?_,
    weight:=?_,second_leading:=?_,parity:=parityBound,determinant:=?_,metadata_bound:=metaBound,
    memory_frame:=?_,index_frame:=?_,register_frame:=?_ }⟩
  · exact (old 1500 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans progress.parent_count
  · exact (old 1515 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans progress.cut
  · exact (old 1512 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans progress.second_degree
  · exact (old 1514 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans progress.second_count
  · rw [qCount]
    exact (NLAPolynomialEuclideanDivision.euclidean_support N C D hD degreeC).1.trans_le (by exact_mod_cast lp)
  · intro i hi
    rw [arena,qRel]
    exact qWords i (by rw [qCount] at hi;exact hi)
  · intro i hi
    rw [arena,dPtr,oldComplex _ P i hi (by have h:=progress.second_buffer_before;omega)]
    exact progress.second_words i (by omega)
  · intro i hi
    rw [arena,rRel]
    exact rWords i (by omega)
  · rw [rootCount];exact progress.root_count
  · rw [rootPtr,rootCount];exact progress.root_before.trans mono
  · rw [arena,rootPtr,rootCount]
    obtain ⟨wa,wb,wc,wd⟩:=progress.root_words
    refine ⟨?_,?_,?_,?_⟩
    · intro i hi
      rw [oldComplex _ (middle.indices 1609) i hi (by have h:=progress.root_before;omega)]
      exact wa i hi
    · intro i hi
      rw [oldComplex _ (middle.indices 1609) i hi (by have h:=progress.root_before;omega)]
      exact wb i hi
    · intro i hi
      rw [oldComplex _ (middle.indices 1609) i hi (by have h:=progress.root_before;omega)]
      exact wc i hi
    · intro i hi
      rw [oldComplex _ (middle.indices 1609) i hi (by have h:=progress.root_before;omega)]
      exact wd i hi
  · rw [rootCount];exact progress.root_support
  · rw [weight,progress.weight]
  · apply Complex.ext
    · exact (registers 38 (by decide) (by decide) (by decide)).trans (congrArg Complex.re progress.second_leading)
    · exact (registers 39 (by decide) (by decide) (by decide)).trans (congrArg Complex.im progress.second_leading)
  · rw [determinant_compose,determinant_step,progress.determinant,paritySign,map_neg,neg_one_mul]
  · intro x hx hs
    change ∀ x,(x < middle.indices 1600+middle.indices 1601 ∨ middle.indices 1600+newF ≤ x) →
      final.memory x=middle.memory x at memory
    rw [←frontier,progress.arena] at memory
    rw [memory x (hx.imp (fun h => h.trans_le (Nat.add_le_add_left progress.frontier_mono _)) id)]
    exact progress.memory_frame x (hx.imp id (fun h => (Nat.add_le_add_left mono _).trans h)) hs
  · intro i hi
    exact (old i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)).trans (progress.index_frame i hi)
  · intro i hi
    exact (registers i (by omega) (by omega) (by omega)).trans (progress.register_frame i hi)

end NLAPolynomialHalfGcdDivisionProgress
end
