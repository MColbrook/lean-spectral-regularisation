module

public import SpectralRegularisation.Implementation.RootSeedStagesWork
public import SpectralRegularisation.Implementation.RootSeedPairCoefficientsExecutionWork
public import SpectralRegularisation.Implementation.RootComplexPairMixExecutionWork

@[expose] public section

/-! Raw step ABI: n0,H15,U16,V17,bits18,column19,firstRow20,secondRow21.
Persistent cache48000..48009/48014, address scratch48010. Mixer48500..48505.
One actual pair normalization and four linear strided mixing passes. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedHessenbergPair
open DeterministicSpectralRegularisation NLARootSeedStages

def captureProgram : Program := [
  .indexLiteral 48008 0 1,
  .indexLiteral 48009 2 2,
  .indexLiteral 48014 1 3,
  .indexAdd 48000 0 48008 4,
  .indexAdd 48001 15 48008 5,
  .indexAdd 48002 16 48008 6,
  .indexAdd 48003 17 48008 7,
  .indexAdd 48004 18 48008 8,
  .indexAdd 48005 19 48008 9,
  .indexAdd 48006 20 48008 10,
  .indexAdd 48007 21 48008 11,
  .indexMul 48010 48000 48006 12,
  .indexAdd 48010 48010 48005 13,
  .indexMul 48010 48009 48010 14,
  .indexAdd 48010 48001 48010 15,
  .read 0 48010 16,
  .indexAdd 48010 48010 48014 17,
  .read 1 48010 18,
  .indexMul 48010 48000 48007 19,
  .indexAdd 48010 48010 48005 20,
  .indexMul 48010 48009 48010 21,
  .indexAdd 48010 48001 48010 22,
  .read 2 48010 23,
  .indexAdd 48010 48010 48014 24,
  .read 3 48010 25,
  .indexAdd 0 48004 48008 26,
  .halt]

def saveLeftProgram : Program := [
  .copy 80 60 1,.copy 81 61 2,.copy 82 62 3,.copy 83 63 4,
  .copy 84 64 5,.copy 85 65 6,.copy 86 66 7,.copy 87 67 8,.halt]

def transposeRightProgram : Program := [
  .copy 60 68 1,.copy 61 69 2,.copy 62 72 3,.copy 63 73 4,
  .copy 64 70 5,.copy 65 71 6,.copy 66 74 7,.copy 67 75 8,.halt]

def rowSetupProgram (baseRegister : ℕ) : Program := [
  .indexMul 48010 48000 48006 1,
  .indexMul 48010 48009 48010 2,
  .indexAdd 15 baseRegister 48010 3,
  .indexMul 48010 48000 48007 4,
  .indexMul 48010 48009 48010 5,
  .indexAdd 16 baseRegister 48010 6,
  .indexAdd 0 48000 48008 7,
  .indexAdd 17 48009 48008 8,
  .halt]

def columnSetupProgram (baseRegister : ℕ) : Program := [
  .indexMul 48010 48009 48006 1,
  .indexAdd 15 baseRegister 48010 2,
  .indexMul 48010 48009 48007 3,
  .indexAdd 16 baseRegister 48010 4,
  .indexAdd 0 48000 48008 5,
  .indexMul 17 48009 48000 6,
  .halt]

def restoreProgram : Program := [
  .indexAdd 0 48000 48008 1,
  .indexAdd 15 48001 48008 2,
  .indexAdd 16 48002 48008 3,
  .indexAdd 17 48003 48008 4,
  .indexAdd 18 48004 48008 5,
  .indexAdd 19 48005 48008 6,
  .indexAdd 20 48006 48008 7,
  .indexAdd 21 48007 48008 8,
  .halt]

def stepSources : List Program := [
  captureProgram,NLARootSeedPairCoefficients.pairProgram,saveLeftProgram,
  rowSetupProgram 48001,NLARootComplexPairMix.mixProgram,
  rowSetupProgram 48002,NLARootComplexPairMix.mixProgram,transposeRightProgram,
  columnSetupProgram 48001,NLARootComplexPairMix.mixProgram,
  columnSetupProgram 48003,NLARootComplexPairMix.mixProgram,restoreProgram]

def stepProgram : Program := stagesProgram stepSources

end NLARootSeedHessenbergPair
end
