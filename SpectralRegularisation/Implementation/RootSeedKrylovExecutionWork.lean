module

public import SpectralRegularisation.Implementation.RootSeedKrylovOutputWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedKrylovMachine
open DeterministicSpectralRegularisation NLARootSeedStages

theorem krylov_runs (s : MachineState) (hpc : s.pc=0) (hL : Layout s) :
    ∃t f, StageRuns krylovSources s t f ∧ t ≤ 200*(s.indices 0+1)^3 ∧ Output s f := by
  obtain ⟨h,hRunsH,hoH⟩:=header_runs s hpc (by have hn:=hL.count;omega)
  obtain ⟨tl,l,heL,hhL,htL,hoL⟩:=loop_correct s {h with pc:=0} hL 0
    ((header_data hoH).pc_transfer 0) (by omega) rfl
  obtain ⟨tt,z,hRunsT,htT,hoT⟩:=tail_runs s {l with pc:=0} hL (hoL.cache.pc_transfer 0) rfl
  have hNil : StageRuns [] {z with pc:=0} 0 {z with pc:=0}:=⟨rfl,rfl,rfl⟩
  have h3:=prepend_runs (stages_execute hRunsT) (stages_halted hRunsT) hNil
  have h2:=prepend_runs heL hhL h3
  have h1:=prepend_runs (stages_execute hRunsH) (stages_halted hRunsH) h2
  let ticks:=(6*s.indices 0+24)+1+tl+1+tt+1
  let f:=shiftedFinal krylovSources {z with pc:=0}
  have hRuns : StageRuns krylovSources s ticks f:=by
    simpa only [krylovSources,headerProgram,tailProgram,ticks,f,shiftedFinal,List.foldr_cons,List.foldr_nil,Nat.add_assoc,Nat.add_zero] using h1
  have hEnd:=shiftedFinal_fields krylovSources {z with pc:=0}
  have hKX : s.indices 16+2*(s.indices 0*s.indices 0) ≤ s.indices 18 :=by
    have hk:=hL.kw
    have hw:=hL.wx
    omega
  refine ⟨ticks,f,hRuns,krylov_clock_bound _ _ _ (by simpa only [Nat.sub_zero] using htL) htT,?_⟩
  constructor
  · exact (congrFun hEnd.2.2 0).trans hoT.count
  · exact (congrFun hEnd.2.2 15).trans hoT.hbase
  · exact (congrFun hEnd.2.2 16).trans hoT.kbase
  · exact (congrFun hEnd.2.2 17).trans hoT.wbase
  · exact (congrFun hEnd.2.2 18).trans hoT.xbase
  · exact (congrFun hEnd.2.2 19).trans hoT.ybase
  · intro i hi
    rw [hEnd.1]
    exact (span_read {l with pc:=0} z (s.indices 16) (s.indices 0*s.indices 0)
      (s.indices 15) (s.indices 0*s.indices 0) hoT.outside (Or.inl hL.hk) i hi).trans (hoL.h_words hL i hi)
  · intro row hr col hc
    rw [hEnd.1]
    have hword:=(hoT.words row hr col hc).trans (hoL.rows col hc row hr)
    simpa only [Nat.mul_comm row (s.indices 0)] using hword
  · intro row hr
    rw [hEnd.1]
    exact (span_read {l with pc:=0} z (s.indices 16) (s.indices 0*s.indices 0)
      (s.indices 18) (s.indices 0) hoT.outside (Or.inr hKX) row hr).trans (hoL.current row hr)
  · intro addr hK hW hX hY
    exact (congrFun hEnd.1 addr).trans ((hoT.outside addr hK).trans (hoL.outside addr hW hX hY))
  · intro i hi
    exact (congrFun hEnd.2.2 i).trans ((hoT.indices i hi).trans (hoL.indices i hi))
  · intro r hr
    exact (congrFun hEnd.2.1 r).trans ((hoT.reals r hr).trans (hoL.reals r hr))

theorem krylovProgram_correct (s : MachineState) (hpc : s.pc=0) (hL : Layout s) :
    ∃t f, execute krylovProgram t s=some f ∧ Halted krylovProgram f ∧
      t ≤ 200*(s.indices 0+1)^3 ∧ Output s f := by
  obtain ⟨t,f,hr,ht,ho⟩:=krylov_runs s hpc hL
  exact ⟨t,f,stages_execute hr,stages_halted hr,ht,ho⟩

end NLARootSeedKrylovMachine
end
