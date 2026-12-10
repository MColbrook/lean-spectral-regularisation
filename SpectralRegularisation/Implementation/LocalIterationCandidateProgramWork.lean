module

/- Actual raw-query/cofactor-to-original-basis candidate join. The imported
   source/program/proof/compiler reuse is attributed with zero repeated credit.
   The final frontier is a bound on the live persistent arrays, not on past
   FFT scratch writes. No whole-iteration or Main claim. -/
public import SpectralRegularisation.Implementation.FFTClientResolventCofactorPairRootWork
public import SpectralRegularisation.Implementation.FFTClientStoredCandidateRootWork
public import SpectralRegularisation.Implementation.RootChargedChainEndpointWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCandidateProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
variable {q R : ℕ}

def saveSetup : List Assignment := [
  .literal 113799 0,
  .add 113700 0 113799,.add 113701 1 113799,.add 113702 2 113799,
  .add 113703 15 113799,.add 113704 16 113799,.add 113705 17 113799,
  .add 113706 18 113799,.add 113707 19 113799,.add 113708 20 113799,
  .add 113709 21 113799,.add 113710 31 113799,
  .add 57100 113700 113799,.add 57101 113701 113799,.add 57102 113702 113799,
  .add 57103 113703 113799,.add 57104 113704 113799,.add 57105 113705 113799,
  .add 57106 113706 113799,.add 57107 113707 113799,.add 57108 113700 113799,
  .add 57109 113710 113799]

def vectorSetup : List Assignment := [
  .add 113711 15 113799,.add 113712 16 113799,
  .add 113713 113710 113799,.add 113714 17 113799,
  .add 58000 113700 113799,.add 58001 113701 113799,.add 58002 113702 113799,
  .add 58003 113703 113799,.add 58004 113707 113799,.add 58005 113704 113799,
  .add 58006 113711 113799,.add 58007 113712 113799,.add 58008 113713 113799,
  .add 58009 113708 113799,.add 58010 113709 113799,.add 58011 113714 113799]

def publish : List Assignment := [.add 31 17 113799]

def sources (scheme : NLAFixedRankMatrix.Scheme q R) : List Program := [
  program saveSetup,NLAFFTClientResolventCofactorPairProgram.pairProgram 32,
  program vectorSetup,NLAFFTClientStoredCandidateProgram.candidateProgram 32 scheme,
  program publish]

def size (scheme : NLAFixedRankMatrix.Scheme q R) : ℕ :=
  ((sources scheme).map List.length).sum

def candidateProgram (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  chainCode (sources scheme) 0 (size scheme)++[.halt]

def cofactorEnd (n r s S B : ℕ) : ℕ :=
  NLAFFTClientResolventCofactorPairGeometry.finalEnd 32 n r s n S B

def compactFrontier (n r s S B : ℕ) : ℕ :=
  NLAFFTClientStoredCandidateGeometry.scratchBase n r s (cofactorEnd n r s S B)

def clock (q R n r s S z B : ℕ) : ℕ :=
  NLAFFTClientResolventCofactorPairProgram.clock 32 n r s n z+
    NLAFFTClientStoredCandidateProgram.clock 32 q R n r s (cofactorEnd n r s S B)+44

theorem setup_lengths : saveSetup.length=22 ∧ vectorSetup.length=16 ∧ publish.length=1 := by
  exact ⟨rfl,rfl,rfl⟩

theorem compiled_length (scheme : NLAFixedRankMatrix.Scheme q R) :
    (chainCode (sources scheme) 0 (size scheme)).length=size scheme :=
  chainCode_length (sources scheme) 0 (size scheme)

theorem program_halted (scheme : NLAFixedRankMatrix.Scheme q R) (s : MachineState)
    (hp : s.pc=size scheme) : Halted (candidateProgram scheme) s := by
  have h:=instruction_at_prefix (chainCode (sources scheme) 0 (size scheme)) [] .halt
  rw [compiled_length] at h
  simpa only [Halted,candidateProgram,hp] using h

theorem chain_executes (scheme : NLAFixedRankMatrix.Scheme q R)
    (initial final : MachineState) (ticks : ℕ) (hp : initial.pc=0)
    (h : ChainExecution (sources scheme) initial ticks final) :
    execute (candidateProgram scheme) ticks initial=some {final with pc:=size scheme} :=
  NLARootChargedChainEndpoint.chain_executes (sources scheme) (size scheme)
    (by change (program saveSetup :: _)≠[];intro h;cases h) initial final ticks hp h

end NLALocalIterationCandidateProgram
