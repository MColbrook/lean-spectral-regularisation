module

public import SpectralRegularisation.Implementation.RootSeedRealPrecisionProgramWork

@[expose] public section

/-! Complete raw/caller real-input precision setup. The only data are the
dimension at Nat0 and nonzero delta at REAL89. The fixed26 instructions
compute the ratio, its least dyadic count and the precision polynomial.
Existing charged composition and natural-code proofs are reused with
zero repeated credit. All scalar and natural registers remain distinct. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedRealPrecisionExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLARootSeedRealPrecisionProgram NLARootSeedRealPrecisionParameters

def countInput (s : MachineState) : ℝ := (s.indices 0:ℝ)*64/s.registers 89

def countLevel (s : MachineState) : ℕ := NLARootRealDyadicCount.ceiling (countInput s)

def modifiedIndices : List ℕ :=
  [0,1,4500,91000,91010,91013,91014,91015,91016,91017,91090,91091,91092]

structure Result (initial final : MachineState) : Prop where
  dimension : final.indices 0=initial.indices 0
  cachedDimension : final.indices 91000=initial.indices 0
  level : final.indices 91010=countLevel initial
  precision : final.indices 4500=(256*initial.indices 0*(countLevel initial+1))^8
  ratio : final.registers 0=countInput initial
  power : final.registers 1=(2:ℝ)^(countLevel initial)
  ratio_bound : countInput initial ≤ final.registers 1
  savedDelta : final.registers 90000=initial.registers 89
  memory : final.memory=initial.memory
  index_frame : ∀i,i ∉ modifiedIndices → final.indices i=initial.indices i
  real_frame : ∀i,4 ≤ i → i ≠ 90000 → final.registers i=initial.registers i

theorem precisionProgram_correct (initial : MachineState) (hp : initial.pc=0)
    (hd : initial.registers 89 ≠ 0) :
    ∃final,execute precisionProgram (3*countLevel initial+23) initial=some final ∧
      Halted precisionProgram final ∧ final.pc=25 ∧ Result initial final := by
  let ready := countReady initial
  obtain ⟨c,hce,hfetch,hcpc,hcr⟩ :=
    NLARootRealDyadicCount.countProgram_in_caller setupPrefix countAfter (.copy 0 0 15) ready rfl
  change execute precisionProgram (3*NLARootRealDyadicCount.ceiling (ready.registers 0)+5)
    ready=some c at hce
  have hlevel : c.indices 0=countLevel initial := by
    simpa [ready,countReady,countLevel,countInput] using hcr.count_eq
  have hreturn := count_return c (by simpa [setupPrefix] using hcpc)
  have hsave := count_save {c with pc:=15} rfl
  let chosen := countSaved {c with pc:=15}
  have hz : c.indices 91090=0 := by
    simpa [ready,countReady] using hcr.index_frame 91090 (by decide)
  have hN : chosen.indices 91000=initial.indices 0 := by
    have h := hcr.index_frame 91000 (by decide)
    simpa [chosen,countSaved,ready,countReady] using h
  have hL : chosen.indices 91010=countLevel initial := by
    simp [chosen,countSaved,hlevel,hz]
  have hzero : chosen.indices 91090=0 := by simp [chosen,countSaved,hz]
  have hpchosen : chosen.pc=beforeParameters.length := rfl
  have hpa := program_in_caller beforeParameters [] .halt precisionAssignments chosen hpchosen
  have hparam :
      execute precisionProgram 9 chosen=some (run precisionAssignments chosen) ∧
      Halted precisionProgram (run precisionAssignments chosen) := by
    rw [precisionProgram_as_parameters]
    simpa only [parameterProgram,Halted,show precisionAssignments.length=9 from rfl] using hpa
  let final := run precisionAssignments chosen
  have hwords := parameter_words (initial.indices 0) (countLevel initial) chosen hN hL hzero
  have hR : final.registers=c.registers := run_reals _ _
  have hM : final.memory=initial.memory := (run_memory _ _).trans hcr.memory_preserved
  have hcached : final.indices 91000=initial.indices 0 :=
    (run_index_outside precisionAssignments chosen 91000 (by decide)).trans hN
  refine ⟨final,?_,hparam.2,?_,?_⟩
  · have he0 := ratio_setup initial hp hd
    have he1 := NLAScalarTrialSelector.execute_trans precisionProgram
      7 (3*NLARootRealDyadicCount.ceiling (ready.registers 0)+5) initial ready c he0 hce
    have he2 := NLAScalarTrialSelector.execute_trans precisionProgram
      (7+(3*NLARootRealDyadicCount.ceiling (ready.registers 0)+5)) 1
      initial c {c with pc:=15} he1 hreturn
    have he3 := NLAScalarTrialSelector.execute_trans precisionProgram
      ((7+(3*NLARootRealDyadicCount.ceiling (ready.registers 0)+5))+1) 1
      initial {c with pc:=15} chosen he2 hsave
    have he4 := NLAScalarTrialSelector.execute_trans precisionProgram
      (((7+(3*NLARootRealDyadicCount.ceiling (ready.registers 0)+5))+1)+1) 9
      initial chosen final he3 hparam.1
    have ht : (((7+(3*NLARootRealDyadicCount.ceiling (ready.registers 0)+5))+1)+1)+9=
        3*countLevel initial+23 := by
      dsimp [ready,countReady,countLevel,countInput]
      omega
    rw [ht] at he4
    exact he4
  · have hpc := run_pc precisionAssignments chosen
    simpa [final,chosen,countSaved,precisionAssignments] using hpc
  · refine ⟨hwords.1,hcached,hwords.2.2,hwords.2.1,?_,?_,?_,?_,hM,?_,?_⟩
    · rw [hR,hcr.input_preserved]
      rfl
    · rw [hR,hcr.power,hlevel]
    · rw [hR]
      simpa [ready,countReady,countInput] using hcr.bound
    · rw [hR,hcr.real_frame 90000 (by decide)]
      simp [ready,countReady]
    · intro i hi
      have h0 : i ≠ 0 := by intro h; subst i; exact hi (by decide)
      have h1 : i ≠ 1 := by intro h; subst i; exact hi (by decide)
      have h10 : i ≠ 91010 := by intro h; subst i; exact hi (by decide)
      have h90 : i ≠ 91090 := by intro h; subst i; exact hi (by decide)
      have hN0 : i ≠ 91000 := by intro h; subst i; exact hi (by decide)
      have hr : final.indices i=chosen.indices i := by
        apply run_index_outside
        intro a ha hia
        have hc : precisionAssignments.all (fun b => decide (destination b ∈ modifiedIndices))=true := by decide
        have ham : destination a ∈ modifiedIndices :=
          of_decide_eq_true (List.all_eq_true.mp hc a ha)
        apply hi
        rw [hia]
        exact ham
      calc
        _=chosen.indices i := hr
        _=c.indices i := by simp [chosen,countSaved,h10]
        _=ready.indices i := hcr.index_frame i (by omega)
        _=initial.indices i := by simp [ready,countReady,h90,hN0]
    · intro i hi hne
      rw [hR,hcr.real_frame i (by omega)]
      exact (countReady_frames initial).2.2 i hi hne

theorem countInput_ge_one (s : MachineState) (hn : 2 ≤ s.indices 0)
    (hd : 0 < s.registers 89) (hu : s.registers 89 ≤ 1) : 1 ≤ countInput s := by
  have hn' : (2:ℝ) ≤ (s.indices 0:ℝ) := by exact_mod_cast hn
  unfold countInput
  apply (le_div_iff₀ hd).mpr
  nlinarith

theorem precisionProgram_log_clock (s : MachineState) (hx : 1 ≤ countInput s) :
    ((3*countLevel s+23 : ℕ):ℝ) ≤ (3/Real.log 2)*Real.log (countInput s)+26 := by
  have h := NLARootRealDyadicCount.ceiling_log_bound (countInput s) hx
  calc
    _=3*(NLARootRealDyadicCount.ceiling (countInput s):ℝ)+23 := by
      unfold countLevel
      push_cast
      ring
    _ ≤ 3*(Real.log (countInput s)/Real.log 2+1)+23 := by linarith
    _=(3/Real.log 2)*Real.log (countInput s)+26 := by ring

theorem precisionProgram_in_caller (before after : Program) (stop : Instruction)
    (s : MachineState) (hp : s.pc=before.length) (hd : s.registers 89 ≠ 0) :
    ∃final,execute (embedProgram before precisionProgram after stop)
        (3*countLevel s+23) s=some final ∧
      (embedProgram before precisionProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+25 ∧ Result s final := by
  let initial : MachineState := {s with pc:=0}
  obtain ⟨f,he,hh,hpc,hr⟩ := precisionProgram_correct initial rfl hd
  have hs : relocateState before.length initial=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hp]
  have hec := embedProgram_execute before precisionProgram after stop _ initial f he
  rw [hs] at hec
  refine ⟨relocateState before.length f,hec,
    embedProgram_halt_target before precisionProgram after stop f hh,
    congrArg (before.length+·) hpc,?_⟩
  exact ⟨hr.dimension,hr.cachedDimension,hr.level,hr.precision,hr.ratio,hr.power,
    hr.ratio_bound,hr.savedDelta,hr.memory,hr.index_frame,hr.real_frame⟩

end NLARootSeedRealPrecisionExecution
end
