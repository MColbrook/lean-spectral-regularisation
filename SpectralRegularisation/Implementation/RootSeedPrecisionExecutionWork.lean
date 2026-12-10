module

public import SpectralRegularisation.Implementation.RootSeedPrecisionMathWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedPrecisionMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootSeedStages

theorem precision_runs (s : MachineState) (hpc : s.pc=0) :
    ∃t f, StageRuns sources s t f ∧ t ≤ 3*Nat.clog 2 (targetQ (s.indices 0))+14 ∧ Output s f :=by
  let a:=run setupAssignments s
  obtain ⟨heA,hhA⟩:=setup_execute s hpc
  obtain ⟨hQ,hZero,hCount⟩:=setup_values s
  obtain ⟨z,heZ,hhZ,hpcZ,hBits,hPow,hCover,hPos,hUpper,hMin,hTarget,hMemory,hReal,hIndex⟩:=
    NLANaturalCeilLog.ceilLogProgram_correct (targetQ (s.indices 0)) {a with pc:=0} rfl hQ
  let out:=run saveAssignments {z with pc:=0}
  obtain ⟨heOut,hhOut⟩:=save_execute {z with pc:=0} rfl
  have h107 : z.indices 107=0:=(hIndex 107 (by decide) (by decide) (by decide) (by decide)).trans hZero
  have hOutBits : out.indices 18=Nat.clog 2 (targetQ (s.indices 0)) :=by
    simpa only [hBits,h107,Nat.add_zero] using save_value {z with pc:=0}
  have hNil : StageRuns [] {out with pc:=0} 0 {out with pc:=0}:=⟨rfl,rfl,rfl⟩
  have h3:=prepend_runs heOut hhOut hNil
  have h2:=prepend_runs heZ hhZ h3
  have h1:=prepend_runs heA hhA h2
  let ticks:=5+1+(3*Nat.clog 2 (targetQ (s.indices 0))+5)+1+1+1
  let f:=shiftedFinal sources {out with pc:=0}
  have hRuns : StageRuns sources s ticks f :=by
    simpa only [sources,ticks,f,shiftedFinal,List.foldr_cons,List.foldr_nil,Nat.add_assoc,Nat.add_zero] using h1
  have hEnd:=shiftedFinal_fields sources {out with pc:=0}
  have hFinalBits : f.indices 18=Nat.clog 2 (targetQ (s.indices 0)):=(congrFun hEnd.2.2 18).trans hOutBits
  refine ⟨ticks,f,hRuns,by dsimp [ticks];omega,?_⟩
  constructor
  · exact (congrFun hEnd.2.2 0).trans ((save_other {z with pc:=0} 0 (by decide)).trans
      ((hIndex 0 (by decide) (by decide) (by decide) (by decide)).trans hCount))
  · exact hFinalBits
  · rw [hFinalBits]
    exact (congrFun hEnd.2.2 103).trans ((save_other {z with pc:=0} 103 (by decide)).trans
      (by simpa only [hBits] using hPow))
  · rw [hFinalBits]
    simpa only [hPow,hBits] using hCover
  · intro k hk
    rw [hFinalBits]
    simpa only [hBits] using (hMin k hk).1
  · exact (congrFun hEnd.2.2 105).trans ((save_other {z with pc:=0} 105 (by decide)).trans hTarget)
  · exact hEnd.1.trans ((run_memory saveAssignments {z with pc:=0}).trans
      (hMemory.trans (run_memory setupAssignments s)))
  · exact hEnd.2.1.trans ((run_reals saveAssignments {z with pc:=0}).trans
      (hReal.trans (run_reals setupAssignments s)))
  · intro i hi
    exact (congrFun hEnd.2.2 i).trans ((save_other {z with pc:=0} i (by omega)).trans
      ((hIndex i (by omega) (by omega) (by omega) (by omega)).trans (setup_high s i hi)))

theorem precisionProgram_correct (s : MachineState) (hpc : s.pc=0) :
    ∃t f, execute precisionProgram t s=some f ∧ Halted precisionProgram f ∧
      t ≤ 3*Nat.clog 2 (targetQ (s.indices 0))+14 ∧ Output s f :=by
  obtain ⟨t,f,hr,ht,ho⟩:=precision_runs s hpc
  exact ⟨t,f,stages_execute hr,stages_halted hr,ht,ho⟩

theorem precisionProgram_correct_linear (s : MachineState) (hpc : s.pc=0) :
    ∃t f, execute precisionProgram t s=some f ∧ Halted precisionProgram f ∧
      t ≤ 12*s.indices 0+38 ∧ Output s f :=by
  obtain ⟨t,f,he,hh,ht,ho⟩:=precisionProgram_correct s hpc
  have hb : Nat.clog 2 (targetQ (s.indices 0)) ≤ 8+4*s.indices 0 :=by
    rw [←ho.bits]
    exact ho.bit_bound
  exact ⟨t,f,he,hh,by omega,ho⟩

end NLARootSeedPrecisionMachine
end
