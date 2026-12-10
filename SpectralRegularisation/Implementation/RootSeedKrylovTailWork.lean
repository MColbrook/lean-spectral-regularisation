module

public import SpectralRegularisation.Implementation.RootSeedKrylovLoopControlWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedKrylovMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootSeedStages

structure TailOutput (initial s f : MachineState) : Prop where
  count : f.indices 0=initial.indices 0
  hbase : f.indices 15=initial.indices 15
  kbase : f.indices 16=initial.indices 16
  wbase : f.indices 17=initial.indices 17
  xbase : f.indices 18=initial.indices 18
  ybase : f.indices 19=initial.indices 19
  words : ∀row < initial.indices 0, ∀col < initial.indices 0,
    NLAPolynomialDegree.readComplex f.memory (initial.indices 16) (initial.indices 0*row+col)=
      NLAPolynomialDegree.readComplex s.memory (initial.indices 17) (initial.indices 0*col+row)
  outside : SpanFrame s f (initial.indices 16) (initial.indices 0*initial.indices 0)
  indices : ∀i, 60100 ≤ i → f.indices i=s.indices i
  reals : ∀r, 10 ≤ r → f.registers r=s.registers r

theorem tail_clock_bound (N t : ℕ)
    (ht : t ≤ NLAOrdinaryRectangularTransposeProgram.transposeClock N N) :
    4+1+t+1+6+1+0 ≤ 11*N*N+21*N+29 := by
  calc
    _≤4+1+NLAOrdinaryRectangularTransposeProgram.transposeClock N N+1+6+1+0 := by omega
    _=_ :=by simp only [NLAOrdinaryRectangularTransposeProgram.transposeClock];ring

theorem tail_runs (initial s : MachineState) (hL : Layout initial) (hc : Cache initial s) (hpc : s.pc=0) :
    ∃t f, StageRuns tailSources s t f ∧ t ≤ 11*initial.indices 0*initial.indices 0+21*initial.indices 0+29 ∧
      TailOutput initial s f := by
  let a:=run transposeAssignments s
  obtain ⟨heA,hhA,hpcA⟩:=transpose_execute s hpc
  obtain ⟨h3200,h3201,h3202,h3203⟩:=transpose_values hc
  have hcA : Cache initial a:=setters_cache hc transposeAssignments (by simp)
  obtain ⟨tz,z,heZ,hhZ,htZ,hwZ,hmZ,hfZ⟩:=transpose_kernel (initial.indices 0) (initial.indices 17) (initial.indices 16)
    (by simpa only [Nat.mul_assoc] using hL.kw) {a with pc:=0} rfl ⟨h3200,h3201,h3202,h3203⟩
  have hcZ : Cache initial z:=(hcA.pc_transfer 0).kernel hfZ
  let o:=run restoreAssignments {z with pc:=0}
  obtain ⟨heO,hhO,hpcO⟩:=restore_execute {z with pc:=0} rfl
  obtain ⟨h0,h15,h16,h17,h18,h19⟩:=restore_values (hcZ.pc_transfer 0)
  have hNil : StageRuns [] {o with pc:=0} 0 {o with pc:=0}:=⟨rfl,rfl,rfl⟩
  have h3:=prepend_runs heO hhO hNil
  have h2:=prepend_runs heZ hhZ h3
  have h1:=prepend_runs heA hhA h2
  let f:=shiftedFinal tailSources {o with pc:=0}
  let ticks:=4+1+tz+1+6+1+0
  have hRuns : StageRuns tailSources s ticks f:=by
    convert h1 using 1 <;> dsimp [tailSources,ticks,f,shiftedFinal] <;> ring
  have hEnd:=shiftedFinal_fields tailSources {o with pc:=0}
  have hMem : f.memory=z.memory:=hEnd.1.trans (run_memory _ _)
  refine ⟨ticks,f,hRuns,tail_clock_bound _ _ htZ,?_⟩
  constructor
  · exact (congrFun hEnd.2.2 0).trans h0
  · exact (congrFun hEnd.2.2 15).trans h15
  · exact (congrFun hEnd.2.2 16).trans h16
  · exact (congrFun hEnd.2.2 17).trans h17
  · exact (congrFun hEnd.2.2 18).trans h18
  · exact (congrFun hEnd.2.2 19).trans h19
  · intro row hr col hc'
    rw [hMem]
    simpa only [a,run_memory] using hwZ row hr col hc'
  · intro addr ha
    exact (congrFun hMem addr).trans (by simpa only [a,run_memory] using hmZ addr ha)
  · intro i hi
    exact (congrFun hEnd.2.2 i).trans ((setters_high restoreAssignments (by simp) _ i hi).trans
      ((hfZ.indices i (by omega)).trans (setters_high transposeAssignments (by simp) s i hi)))
  · intro r hr
    exact (congrFun hEnd.2.1 r).trans ((congrFun (run_reals restoreAssignments {z with pc:=0}) r).trans
      ((hfZ.reals r hr).trans (congrFun (run_reals transposeAssignments s) r)))

end NLARootSeedKrylovMachine
end
