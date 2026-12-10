module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorCompactionCopyCallsWork
public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorCompactionSetupWork

@[expose] public section

/-! Complete actual positive compaction branch: two copied rows, one real
flag store and the executed q increment. Each child trace is produced here. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorCompactionPositiveExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLALocalIterationLowNumeratorCompactionProgram NLALocalIterationLowNumeratorCompactionData
open NLALocalIterationLowNumeratorCompactionCopyCalls NLALocalIterationLowNumeratorCompactionSetup
open NLALocalIterationLowNumeratorLayout

def basisSource (original : MachineState) (j : ℕ) : ℕ :=
  basisStar (original.indices 0) (original.indices 1) (original.indices 31)+2*(j*original.indices 0)

def basisTarget (original : MachineState) (q : ℕ) : ℕ :=
  compactBasisStar (original.indices 0) (original.indices 1) (original.indices 31)+2*(q*original.indices 0)

def coefficientSource (original : MachineState) (j : ℕ) : ℕ :=
  coefficientPlain (original.indices 0) (original.indices 1) (original.indices 31)+2*(j*original.indices 1)

def coefficientTarget (original : MachineState) (q : ℕ) : ℕ :=
  compactCoefficients (original.indices 0) (original.indices 1) (original.indices 31)+2*(q*original.indices 1)

structure Result (original : MachineState) (j q : ℕ) (initial final : MachineState) : Prop where
  cache : Cache original j (q+1) final
  stages : ∃ b c : MachineState,
    NLALocalIterationLowNumeratorCompactionCopyCalls.Result original j q (original.indices 0)
      (basisSource original j) (basisTarget original q) initial b ∧
    NLALocalIterationLowNumeratorCompactionCopyCalls.Result original j q (original.indices 1)
      (coefficientSource original j) (coefficientTarget original q) b c ∧
    final.memory=(published original q c).memory ∧
    final.indices=(published original q c).indices ∧
    final.registers=(published original q c).registers

theorem result_output_pc {original initial final : MachineState} {j q : ℕ}
    (h : Result original j q initial final) (pc : ℕ) : Result original j q initial {final with pc:=pc} := by
  refine ⟨by exact {h.cache with toCore:=h.cache.toCore.output_pc pc},?_⟩
  exact h.stages

theorem positiveProgram_correct (original initial : MachineState) (j q : ℕ)
    (hp : initial.pc=0) (h : Cache original j q initial) (hj : j < original.indices 1) :
    ∃ ticks final,execute positiveProgram ticks initial=some final ∧ Halted positiveProgram final ∧
      ticks <= positiveClock (original.indices 0) (original.indices 1) ∧ Result original j q initial final := by
  let a:=run basisAssignments {initial with pc:=0}
  obtain ⟨heA,hhA,_⟩:=program_correct basisAssignments {initial with pc:=0} rfl
  obtain ⟨tb,b,heB,hhB,htB,hB⟩:=basis_correct original initial j q h hj
  let c:=run coefficientAssignments {b with pc:=0}
  obtain ⟨heC,hhC,_⟩:=program_correct coefficientAssignments {b with pc:=0} rfl
  obtain ⟨td,d,heD,hhD,htD,hD⟩:=coefficient_correct original b j q hB.cache hj
  let e:=published original q {d with pc:=0}
  have hd0 : Cache original j q {d with pc:=0}:=by exact {hD.cache with toCore:=hD.cache.toCore.output_pc 0}
  obtain ⟨heE,hhE⟩:=publish_correct rfl hd0
  have hResult : Result original j q initial e:=⟨published_cache hd0,⟨b,d,hB,hD,rfl,rfl,rfl⟩⟩
  let ticks:=9+1+(tb+1+(9+1+(td+1+(3+1+0))))
  have hTrace : ChainExecution positiveSources initial ticks e:=
    .cons _ _ initial a e 9 _ heA hhA (.cons _ _ a b e tb _ heB hhB
      (.cons _ _ b c e 9 _ heC hhC (.cons _ _ c d e td _ heD hhD
      (.cons _ [] d e e 3 0 heE hhE (.nil e)))))
  refine ⟨ticks,{e with pc:=positiveSize},positive_chain_executes initial e ticks hp hTrace,
    positive_halted _ rfl,?_,result_output_pc hResult positiveSize⟩
  dsimp [ticks,positiveClock]
  omega

end NLALocalIterationLowNumeratorCompactionPositiveExecution
end
