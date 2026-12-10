module

public import SpectralRegularisation.Implementation.PolynomialMatrixPointInvariantWork

@[expose] public section

noncomputable section
namespace NLAPolynomialMatrixPointExecution
open Matrix DeterministicSpectralRegularisation
open NLAPolynomialMatrixPointProgram NLAPolynomialMatrixPointLayout NLAPolynomialMatrixPointData
open NLAPolynomialMatrixPointInvariant

theorem pointProgram_length {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) :
    (pointProgram scheme).length=(NLAUniformMatrixRoot.rootProgram scheme).length+79 := by
  simp [pointProgram,List.range_succ,block,call,NLANaturalIndexCode.program_length,
    setupAssignments,gatherAAssignments,gatherBAssignments,matrixAssignments,advanceAssignments,
    NLAToomStridedGather.gatherProgram_length,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem loop_execute {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (k m a b output : ℕ) (initial s : MachineState) (hpc : s.pc=address scheme 1)
    (hInv : Invariant q R k m a b output initial 0 s)
    (hA : valuesEnd a k m ≤ output) (hB : valuesEnd b k m ≤ output) :
    ∃ ticks u, execute (pointProgram scheme) ticks s=some u ∧ u.pc=address scheme 9 ∧
      Invariant q R k m a b output initial m u ∧
      ticks ≤ m*(NLAUniformMatrixRoot.rootClock q R k+22*(k*k)+39)+1 := by
  let Inv := Invariant q R k m a b output initial
  have hBody : ∀ (j : ℕ) (v : MachineState), j<m → v.pc=address scheme 1 →
      v.indices 9507=j → v.indices 9501=m → v.indices 9512=1 → Inv j v →
      ∃ ticks u, execute (pointProgram scheme) ticks {v with pc:=address scheme 2}=some u ∧
        ticks ≤ NLAUniformMatrixRoot.rootClock q R k+22*(k*k)+37 ∧
        (pointProgram scheme)[u.pc]?=some (.indexAdd 9507 9507 9512 (address scheme 1)) ∧
        u.indices 9507=j ∧ u.indices 9501=m ∧ u.indices 9512=1 ∧
        Inv (j+1) (countedLoopBump u 9507 9512 (address scheme 1)) := by
    intro j v hj hpc hjReg hmReg h1Reg hI
    exact body_execute scheme hq k m a b output j initial {v with pc:=address scheme 2}
      rfl (invariant_pc q R k m a b output j (address scheme 2) initial v hI) hj hA hB
  obtain ⟨ticks,u,he,hpcFinal,hjFinal,hmFinal,h1Final,hIFinal,ht⟩ :=
    countedLoop_execution_at (pointProgram scheme) 9507 9501 9512 (address scheme 1) (address scheme 2)
      (address scheme 9) m (NLAUniformMatrixRoot.rootClock q R k+22*(k*k)+37)
      (by decide) (by decide) (guard_instruction scheme) Inv hBody m 0 s (by omega)
      hpc hInv.cached.counter hInv.cached.points hInv.cached.one hInv
  have hI : Invariant q R k m a b output initial m u := by
    rcases hIFinal with ⟨hc,hp,hm,hi,hr⟩
    rcases hc with ⟨hk,hm0,hA,hB,ht,ha,hb,ho,hcells,h1,h2,h0,hstride⟩
    exact ⟨⟨hk,hm0,hA,hB,ht,ha,hb,ho,hcells,h1,h2,h0,hstride⟩,hp,hm,hi,hr⟩
  exact ⟨ticks,u,he,hpcFinal,hI,by simpa only [Nat.add_assoc] using ht⟩

/-- One fixed point-product program for a fixed rational scheme, with
arbitrary ordinary value tables, all order/point zero cases and computed
temporary arrays. Inputs are actual words; no product table is assumed. -/
theorem pointProgram_correct {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (k m a b output : ℕ) (s : MachineState) (hpc : s.pc=0)
    (hk : s.indices 0=k) (hm : s.indices 1=m) (ha : s.indices 15=a)
    (hb : s.indices 16=b) (houtput : s.indices 17=output)
    (hA : valuesEnd a k m ≤ output) (hB : valuesEnd b k m ≤ output) :
    ∃ ticks u, execute (pointProgram scheme) ticks s=some u ∧ Halted (pointProgram scheme) u ∧
      ticks ≤ m*(NLAUniformMatrixRoot.rootClock q R k+22*(k*k)+39)+21 ∧
      (∀ t<m, NLAMatrixMemoryRefinement.readMatrix u.memory (pointBase output k t) k=
        pointMatrix s.memory a k m t*pointMatrix s.memory b k m t) ∧
      (∀ z, (z<output ∨ valuesEnd output k m ≤ z) →
        (z<temporaryA output k m ∨ endAddress q R output k m ≤ z) → u.memory z=s.memory z) ∧
      (∀ i, 9540 ≤ i → u.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → u.registers i=s.registers i) := by
  have hStart : s.pc=address scheme 0 := by simpa [address] using hpc
  obtain ⟨ready,hSetup,hpcReady,hCache,hMem,hReals,hIdx⟩ :=
    setup_execute_cached scheme k m a b output s hStart hk hm ha hb houtput
  have hInv : Invariant q R k m a b output s 0 ready := by
    refine ⟨hCache,?_,?_,hIdx,?_⟩
    · intro j hj
      omega
    · intro z hzo hza
      exact congrFun hMem z
    · intro i hi
      exact congrFun hReals i
  obtain ⟨tl,u,hLoop,hpcFinal,hIFinal,ht⟩ :=
    loop_execute scheme hq k m a b output s ready hpcReady hInv hA hB
  have hExec : execute (pointProgram scheme) (20+tl) s=some u := by
    rw [execute_add,hSetup,Option.bind_some]
    exact hLoop
  exact ⟨20+tl,u,hExec,program_halted scheme u hpcFinal,by omega,
    hIFinal.products,hIFinal.memoryFrame,hIFinal.indexFrame,hIFinal.realFrame⟩

theorem pointProgram_in_caller {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (before after : Program) (stop : Instruction) (k m a b output : ℕ) (s : MachineState)
    (hpc : s.pc=before.length) (hk : s.indices 0=k) (hm : s.indices 1=m)
    (ha : s.indices 15=a) (hb : s.indices 16=b) (houtput : s.indices 17=output)
    (hA : valuesEnd a k m ≤ output) (hB : valuesEnd b k m ≤ output) :
    ∃ ticks u, execute (embedProgram before (pointProgram scheme) after stop) ticks s=some u ∧
      (embedProgram before (pointProgram scheme) after stop)[u.pc]?=some stop ∧
      ticks ≤ m*(NLAUniformMatrixRoot.rootClock q R k+22*(k*k)+39)+21 ∧
      (∀ t<m, NLAMatrixMemoryRefinement.readMatrix u.memory (pointBase output k t) k=
        pointMatrix s.memory a k m t*pointMatrix s.memory b k m t) ∧
      (∀ z, (z<output ∨ valuesEnd output k m ≤ z) →
        (z<temporaryA output k m ∨ endAddress q R output k m ≤ z) → u.memory z=s.memory z) ∧
      (∀ i, 9540 ≤ i → u.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → u.registers i=s.registers i) := by
  let initial : MachineState := {s with pc:=0}
  obtain ⟨ticks,u,he,hh,ht,hProducts,hMem,hIdx,hReals⟩ :=
    pointProgram_correct scheme hq k m a b output initial rfl hk hm ha hb houtput hA hB
  have hStart : relocateState before.length initial=s := by
    cases s
    simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨ticks,relocateState before.length u,?_,?_,ht,hProducts,hMem,hIdx,hReals⟩
  · simpa only [hStart] using embedProgram_execute before (pointProgram scheme) after stop ticks initial u he
  · exact embedProgram_halt_target before (pointProgram scheme) after stop u hh

end NLAPolynomialMatrixPointExecution
