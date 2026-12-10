module

public import SpectralRegularisation.Implementation.NaturalIndexCodeWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialPricedScanWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLANaturalIndexCode
def localWidth (T s r l:ℕ):ℕ:=1681*(T+1)*(max r l*s)+1
def widthArgs : List Assignment := [.literal 193101 0,.literal 193102 1,.literal 193103 1681,
 .sub 193104 187440 187430,.add 191410 187430 193104,.mul 193105 191410 190379,
 .add 193106 190302 193102,.mul 193106 193103 193106,.mul 193107 193106 193105,
 .add 187500 193107 193102,.add 187515 180000 193101]
theorem local_width_args(a:MachineState):
    let f:=run widthArgs a
    f.indices 191410=max (a.indices 187430) (a.indices 187440) ∧
      f.indices 193105=max (a.indices 187430) (a.indices 187440)*a.indices 190379 ∧
      f.indices 193106=1681*(a.indices 190302+1) ∧
      f.indices 187500=localWidth (a.indices 190302) (a.indices 190379) (a.indices 187430) (a.indices 187440) ∧
      f.indices 187515=a.indices 180000 ∧ f.indices 31=a.indices 31 := by
  intro f
  have mx:a.indices 187430+(a.indices 187440-a.indices 187430)=max (a.indices 187430) (a.indices 187440):=by omega
  simp [f,widthArgs,run,applyAssignment,destination,value,Function.update,localWidth,mx]
def arrangeBanks:List Assignment:=[.literal 193108 0,.literal 193109 2,.mul 193110 187515 187500,
  .mul 193110 193109 193110,.mul 193111 193110 187500,.add 187530 31 193108,
  .add 187531 187530 193110,.add 187532 187531 193111,.add 187533 187532 193110,.add 31 187533 193111]
def coefficientWords(n m:ℕ):ℕ:=2*(n*m)
def gramWords(n m:ℕ):ℕ:=coefficientWords n m*m
theorem arranged_banks(a:MachineState):
  let f:=run arrangeBanks a
  let C:=coefficientWords (a.indices 187515) (a.indices 187500)
  let G:=gramWords (a.indices 187515) (a.indices 187500)
  f.indices 187530=a.indices 31 ∧ f.indices 187531=a.indices 31+C ∧
    f.indices 187532=a.indices 31+C+G ∧ f.indices 187533=a.indices 31+C+G+C ∧
    f.indices 31=a.indices 31+C+G+C+G:=by
  simp [arrangeBanks,run,applyAssignment,destination,value,Function.update,coefficientWords,gramWords]
def reserveLocalBanks:=widthArgs++arrangeBanks
end NLARootBatch.LocalTarget
end
