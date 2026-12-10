module

public import SpectralRegularisation.Implementation.RootSeedToeplitzLoopWork
public import SpectralRegularisation.Implementation.RootSeedKrylovWordBridgeWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedToeplitzMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootSeedStages NLARootSeedKrylovMachine

structure Output (s f : MachineState) : Prop where
  count : f.indices 0=s.indices 0
  source : f.indices 15=s.indices 15
  target : f.indices 16=s.indices 16
  matrix : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 16) f.memory=
    upperWords (s.indices 0) (s.indices 15) s.memory
  outside : SpanFrame s f (s.indices 16) (s.indices 0*s.indices 0)
  indices : ∀i,66100 ≤ i → f.indices i=s.indices i
  reals : ∀r,10 ≤ r → f.registers r=s.registers r

theorem Output.words {s f : MachineState} (h : Output s f) (row col : ℕ)
    (hr : row < s.indices 0) (hc : col < s.indices 0) :
    NLAPolynomialDegree.readComplex f.memory (s.indices 16) (s.indices 0*row+col)=
      if row ≤ col then NLAPolynomialDegree.readComplex s.memory (s.indices 15) (col-row) else 0 :=by
  have he:=congrFun (congrFun h.matrix ⟨row,hr⟩) ⟨col,hc⟩
  change NLAPolynomialDegree.readComplex f.memory (s.indices 16) (row*s.indices 0+col)=
    (if row ≤ col then NLAPolynomialDegree.readComplex s.memory (s.indices 15) (col-row) else 0) at he
  simpa only [Nat.mul_comm] using he

theorem upper_clock_bound (N th tl : ℕ) (hh : th ≤ 6*(N*N)+18)
    (hl : tl ≤ N*iterationClock N+1) :
    th+1+tl+1+3+1 ≤ 100*(N+1)^2 :=by
  calc
    _ ≤ (6*(N*N)+18)+1+(N*iterationClock N+1)+1+3+1:=by omega
    _ ≤ 100*(N+1)^2 :=by unfold iterationClock;ring_nf;omega

theorem upper_runs (s : MachineState) (hpc : s.pc=0)
    (hSep : s.indices 15+2*s.indices 0 ≤ s.indices 16) :
    ∃t f, StageRuns sources s t f ∧ t ≤ 100*(s.indices 0+1)^2 ∧ Output s f :=by
  obtain ⟨th,h,hrH,htH,hoH⟩:=header_runs s hpc
  obtain ⟨tl,l,heL,hhL,htL,hoL⟩:=loop_correct s {h with pc:=0} hSep 0
    ((header_data hoH).pc_transfer 0) (by omega) rfl
  let o:=run restoreAssignments {l with pc:=0}
  obtain ⟨heO,hhO,hpcO⟩:=program_correct restoreAssignments {l with pc:=0} rfl
  obtain ⟨h0O,h15O,h16O⟩:=restore_values (hoL.cache.pc_transfer 0)
  have hNil : StageRuns [] {o with pc:=0} 0 {o with pc:=0}:=⟨rfl,rfl,rfl⟩
  have h3:=prepend_runs heO hhO hNil
  have h2:=prepend_runs heL hhL h3
  have h1:=prepend_runs (stages_execute hrH) (stages_halted hrH) h2
  let ticks:=th+1+tl+1+3+1
  let f:=shiftedFinal sources {o with pc:=0}
  have hRuns : StageRuns sources s ticks f :=by
    convert h1 using 1 <;> dsimp [sources,headerProgram,ticks,f,shiftedFinal,restoreProgram,restoreAssignments] <;> ring
  have hEnd:=shiftedFinal_fields sources {o with pc:=0}
  have hMem : f.memory=l.memory:=hEnd.1.trans (run_memory restoreAssignments {l with pc:=0})
  have htL' : tl ≤ s.indices 0*iterationClock (s.indices 0)+1:=by simpa using htL
  refine ⟨ticks,f,hRuns,upper_clock_bound _ th tl htH htL',?_⟩
  constructor
  · exact (congrFun hEnd.2.2 _).trans h0O
  · exact (congrFun hEnd.2.2 _).trans h15O
  · exact (congrFun hEnd.2.2 _).trans h16O
  · ext row col
    change NLAPolynomialDegree.readComplex f.memory (s.indices 16) (row.val*s.indices 0+col.val)=
      if row.val ≤ col.val then NLAPolynomialDegree.readComplex s.memory (s.indices 15)
        (col.val-row.val) else 0
    rw [hMem]
    simpa only [Nat.mul_comm] using hoL.done row.val row.isLt col.val col.isLt
  · intro addr ha
    exact (congrFun hMem addr).trans (hoL.outside addr ha)
  · intro i hi
    exact (congrFun hEnd.2.2 i).trans
      ((setters_high restoreAssignments (by simp) _ i hi).trans (hoL.indices i hi))
  · intro r hr
    exact (congrFun hEnd.2.1 r).trans
      ((congrFun (run_reals restoreAssignments {l with pc:=0}) r).trans (hoL.reals r hr))

theorem upperProgram_correct (s : MachineState) (hpc : s.pc=0)
    (hSep : s.indices 15+2*s.indices 0 ≤ s.indices 16) :
    ∃t f, execute upperProgram t s=some f ∧ Halted upperProgram f ∧
      t ≤ 100*(s.indices 0+1)^2 ∧ Output s f :=by
  obtain ⟨t,f,hr,ht,ho⟩:=upper_runs s hpc hSep
  exact ⟨t,f,stages_execute hr,stages_halted hr,ht,ho⟩

end NLARootSeedToeplitzMachine
end
