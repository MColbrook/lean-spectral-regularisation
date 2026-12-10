module

public import SpectralRegularisation.Implementation.RootOldPoleInitialRuntimeDataWork
public import SpectralRegularisation.Implementation.RootOldPoleInitialScalarProgramWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

/-! One complete fixed initial old-pole program. Its eight stages execute
the approved scalar prelude and all existing physical producers once each.
Nat107600..107699 caches the original dimension/frontier and low metadata.
Final Nat15..21 explicitly publishes lambda,K,q,q,X,Y,Bnew for old-pole use. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleInitialRuntimeProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

def protectedIndices : List ℕ := [22,23,24,25,26,27,28,29,30,32,33,34,35,4500]

def saveAssignments : List Assignment :=
  [.literal 107690 0,.add 107600 0 107690,.add 107631 31 107690]++
    protectedIndices.zipIdx.map (fun entry=>.add (107640+entry.2) entry.1 107690)

def publishAssignments : List Assignment :=
  [.add 0 107600 107690,.literal 1 1,
    .add 15 91081 107690,.add 16 106160 107690,
    .add 17 91092 107690,.add 18 91092 107690,
    .add 19 91088 107690,.add 20 91089 107690,.add 21 106400 107690]++
      protectedIndices.zipIdx.map (fun entry=>.add entry.1 (107640+entry.2) 107690)

def sources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program :=
  [program saveAssignments,NLARootOldPoleInitialScalar.scalarProgram,
    NLARootSeedFlatVectorProgram.flatVectorProgram,NLARootOldPoleCoreScalar.coreProgram,
    NLARootOldPoleDirectionProductsProgram.directionProductsProgram,
    NLARootOldPoleOuterAllocated.outerProgram scheme,
    NLARootOldPoleUpdateExecution.updateProgram,program publishAssignments]

def size {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : ℕ :=
  ((sources scheme).map List.length).sum

def initialRuntimeProgram {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  chainCode (sources scheme) 0 (size scheme)++[.halt]

theorem assignment_lengths : saveAssignments.length=17 ∧ publishAssignments.length=23 := by decide

theorem sources_length {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) :
    (sources scheme).length=8 := by rfl

theorem program_halted {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (s : MachineState) (hp : s.pc=size scheme) : Halted (initialRuntimeProgram scheme) s := by
  have h:=instruction_at_prefix (chainCode (sources scheme) 0 (size scheme)) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,initialRuntimeProgram,hp,size] using h

theorem chain_executes {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    {initial final : MachineState} {ticks : ℕ}
    (h : ChainExecution (sources scheme) initial ticks final) (hp : initial.pc=0) :
    execute (initialRuntimeProgram scheme) ticks initial=some {final with pc:=size scheme} := by
  exact NLARootChargedChainEndpoint.chain_executes (sources scheme) (size scheme)
    (by change (_::_)≠[];intro h;cases h) initial final ticks hp h

end NLARootOldPoleInitialRuntimeProgram
end
