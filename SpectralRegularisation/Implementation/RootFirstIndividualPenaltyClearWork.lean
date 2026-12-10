module

public import SpectralRegularisation.Implementation.RootFirstIndividualPenaltyStateWork
public import SpectralRegularisation.Implementation.RootFirstIndividualPenaltyMathWork

@[expose] public section

/-! Actual fresh zero-table prefix and exact restoration. This has only
the physical dimension premise; no initialized memory is assumed. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualPenalty
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

structure Cleared (n : ℕ) (initial final : MachineState) : Prop where
  dimension : final.indices 0=n
  right_rank : final.indices 1=initial.indices 1
  left_rank : final.indices 2=initial.indices 2
  source15 : final.indices 15=initial.indices 15
  source16 : final.indices 16=initial.indices 16
  frontier : final.indices 31=initial.indices 31+2*(n*n)
  error_pointer : final.indices 118000=initial.indices 31
  column_pointer : final.indices 118001=initial.indices 110010
  row_pointer : final.indices 118002=initial.indices 110011
  zero_words : ∀ j : ℕ,j < 2*(n*n) → final.memory (initial.indices 31+j)=0
  memory : ∀ a : ℕ,a < initial.indices 31 ∨ initial.indices 31+2*(n*n) ≤ a →
    final.memory a=initial.memory a
  indices : ∀ i : ℕ,4 ≤ i → i≠15 → i≠16 → i≠31 →
    i≠118000 → i≠118001 → i≠118002 → (i < 124000 ∨ 124200 ≤ i) →
    final.indices i=initial.indices i
  reals : ∀ i : ℕ,1 ≤ i → final.registers i=initial.registers i

theorem clear_prefix (n : ℕ) (initial : MachineState) (hn : initial.indices 0=n) :
    ∃ ticks final,ChainExecution (sources.take 3) initial ticks final ∧
      ticks ≤ 8*n^2+29 ∧ Cleared n initial final := by
  rcases prepared_values initial with ⟨hz,htwo,hN,h1,h2,h15,h16,hF,hNN,hWords,hCount,hBase⟩
  have hCountN : (prepared initial).indices 0=2*(n*n) := by rw [hCount,hn]
  obtain ⟨tz,z,heZ,hhZ,_,htZ,hZero,hMem,hZCount,_,hZI,hZR⟩:=
    NLAMemoryZero.zeroProgram_correct (2*(n*n)) (initial.indices 31)
      {prepared initial with pc:=0} rfl hCountN hBase
  have hCache (i : ℕ) (hi : 4 ≤ i) : z.indices i=(prepared initial).indices i :=hZI i hi
  have hzZ : z.indices 124090=0 := (hCache _ (by decide)).trans hz
  rcases restored_values z hzZ with ⟨r0,r1,r2,r15,r16,rF,rE,ru,rv⟩
  have r0' : (restored z).indices 0=n :=r0.trans ((hCache _ (by decide)).trans (hN.trans hn))
  have r1' : (restored z).indices 1=initial.indices 1 :=
    r1.trans ((hCache _ (by decide)).trans h1)
  have r2' : (restored z).indices 2=initial.indices 2 :=
    r2.trans ((hCache _ (by decide)).trans h2)
  have r15' : (restored z).indices 15=initial.indices 15 :=
    r15.trans ((hCache _ (by decide)).trans h15)
  have r16' : (restored z).indices 16=initial.indices 16 :=
    r16.trans ((hCache _ (by decide)).trans h16)
  have rF' : (restored z).indices 31=initial.indices 31+2*(n*n) := by
    rw [rF,hCache 124010 (by decide),hF,hCache 124012 (by decide),hWords,hn]
  have rE' : (restored z).indices 118000=initial.indices 31 :=
    rE.trans ((hCache _ (by decide)).trans hF)
  have ru' : (restored z).indices 118001=initial.indices 110010 :=
    ru.trans ((hCache _ (by decide)).trans (prepared_frame initial 110010 (by decide)))
  have rv' : (restored z).indices 118002=initial.indices 110011 :=
    rv.trans ((hCache _ (by decide)).trans (prepared_frame initial 110011 (by decide)))
  have hm : (restored z).memory=z.memory :=restored_memory z
  have hp : (prepared initial).memory=initial.memory :=prepared_memory initial
  have hResult : Cleared n initial (restored z) := by
    refine ⟨r0',r1',r2',r15',r16',rF',rE',ru',rv',?_,?_,?_,?_⟩
    · intro j hj
      rw [hm]
      exact hZero j hj
    · intro a ha
      rw [hm]
      exact (hMem a ha).trans (congrFun hp a)
    · intro i hi h15i h16i h31 hE hu hv hout
      have hr : i∉[0,1,2,15,16,31,118000,118001,118002] := by
        simp only [List.mem_cons,List.not_mem_nil,or_false];omega
      have hpI : i∉[124090,124092,124000,124001,124002,124015,124016,124010,124011,124012,0,16] := by
        simp only [List.mem_cons,List.not_mem_nil,or_false];omega
      exact (restored_frame z i hr).trans ((hCache i hi).trans (prepared_frame initial i hpI))
    · intro i hi
      exact (congrFun (restored_reals z) i).trans
        ((hZR i hi).trans (congrFun (prepared_reals initial) i))
  obtain ⟨heP,hhP,_⟩:=NLANaturalIndexCode.program_correct prepareAssignments {initial with pc:=0} rfl
  obtain ⟨heR,hhR,_⟩:=NLANaturalIndexCode.program_correct restoreAssignments {z with pc:=0} rfl
  have heP12 : execute (NLANaturalIndexCode.program prepareAssignments) 12 {initial with pc:=0}=
      some (prepared initial) :=by simpa only [prepared,assignment_lengths.1] using heP
  have heR9 : execute (NLANaturalIndexCode.program restoreAssignments) 9 {z with pc:=0}=
      some (restored z) :=by simpa only [restored,assignment_lengths.2] using heR
  let ticks:=12+1+(tz+1+(9+1+0))
  have hTrace : ChainExecution (sources.take 3) initial ticks (restored z) := by
    change ChainExecution [NLANaturalIndexCode.program prepareAssignments,NLAMemoryZero.zeroProgram,
      NLANaturalIndexCode.program restoreAssignments] initial ticks (restored z)
    exact .cons _ _ initial (prepared initial) (restored z) 12 _ heP12 hhP
      (.cons _ _ (prepared initial) z (restored z) tz _ heZ hhZ
        (.cons _ [] z (restored z) (restored z) 9 0 heR9 hhR (.nil (restored z))))
  refine ⟨ticks,restored z,hTrace,?_,hResult⟩
  dsimp [ticks]
  nlinarith only [htZ]

end NLARootFirstIndividualPenalty
end
