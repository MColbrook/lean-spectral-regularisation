module

public import SpectralRegularisation.Implementation.StructuredSchurUpdateRootWork
public import SpectralRegularisation.Implementation.StructuredSchurUpdateWordsWork

@[expose] public section

noncomputable section
namespace NLALiveSchurUpdateProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAStructuredSchurUpdateProgram

/-- Destinations2400/2401 precede both raw Schur generator outputs. Copying
the retained factors downward makes all four live arrays caller-controlled
before any recursive child reuses the higher scratch region. -/
def leftCopyArguments : List Assignment := [
  .add 0 1882 1880,.add 15 1870 1880,.add 16 2400 1880]

def rightCopyArguments : List Assignment := [
  .add 0 1882 1880,.add 15 1872 1880,.add 16 2401 1880]

def sources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program :=
  NLAStructuredSchurUpdateProgram.sources scheme++[
    program leftCopyArguments,copyWordsProgram,program rightCopyArguments,copyWordsProgram]

def liveProgram {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  chainCode (sources scheme) 0 (programSize (sources scheme))++[.halt]

def liveClock (q R : ℕ) (d : Data) : ℕ := updateClock q R d+24*d.n*d.w+22

end NLALiveSchurUpdateProgram
