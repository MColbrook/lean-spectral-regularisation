module

public import SpectralRegularisation.Implementation.RootBatchQRSignCacheArenaWork
public import SpectralRegularisation.Implementation.RootBatchQRSignPlacePublishWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
structure SignCacheData (mem : ℕ→ℝ) (base n m b : ℕ) (side : Bool) (z : ℕ→ℕ→ℂ) : Prop where
  data : ∀ p,Resident (26*b) m n (groupMantissa b:ℤ) (fun i j=>signMatrixDigit b side (complexPlane p (z i j)))
    (signCacheColumns base n m p) (signCacheBias base n m p) mem
theorem SignCacheData.retain {mem mem' : ℕ→ℝ} {base n m b : ℕ} {side : Bool} {z : ℕ→ℕ→ℂ}
    (h : SignCacheData mem base n m b side z)
    (words : ∀ x,base≤x → x<signCacheTop base n m → mem' x=mem x) : SignCacheData mem' base n m b side z:=by
  constructor;intro p
  obtain ⟨lb,sb,lc,sc⟩:=sign_cache_location_bounds base n m p
  constructor
  · intro j hj;exact (words _ (by omega) (by omega)).trans ((h.data p).columns j hj)
  · intro i hi;exact (words _ (by omega) (by omega)).trans ((h.data p).biases i hi)

def signCachePorts : List Assignment:=[
  .literal 179040 0,.literal 179041 2,.literal 179042 4,.mul 179043 179042 179000,
  .mul 179044 179043 179051,.add 179044 179050 179044,.add 179043 179043 179041,
  .mul 179043 179043 179010,.add 179044 179044 179043,
  .mul 179045 179000 179041,.add 179044 179044 179045,.mul 179045 179001 179000,
  .mul 179046 179041 179045,.add 179044 179044 179046,.add 132872 179044 179045,
  .add 132870 132872 179001,.add 179046 179045 179001,.add 179046 179046 179000,
  .add 132873 132872 179046,.add 132871 132870 179046,.add 132852 179001 179040,.add 132853 179000 179040]
def cacheRunBase (s : MachineState):=signGroupArena (s.indices 179050) (s.indices 179000) (s.indices 179051) (s.indices 179010)

theorem sign_cache_ports (a : MachineState) (pc : a.pc=0) :
    let f:=run signCachePorts a
    execute (program signCachePorts) 22 a=some f ∧ Halted (program signCachePorts) f ∧
      (∀ p,f.indices (planeColumn p)=signCacheColumns (cacheRunBase a) (a.indices 179000) (a.indices 179001) p) ∧
      (∀ p,f.indices (planeBias p)=signCacheBias (cacheRunBase a) (a.indices 179000) (a.indices 179001) p) ∧
      f.indices 132852=a.indices 179001 ∧ f.indices 132853=a.indices 179000 ∧ f.indices 132702=a.indices 132702 ∧
      f.indices 31=a.indices 31 ∧ f.memory=a.memory ∧ f.registers=a.registers:=by
  intro f;obtain ⟨go,hh,_⟩:=NLANaturalIndexCode.program_correct signCachePorts a pc
  refine ⟨go,hh,?_,?_,?_,?_,?_,?_,run_memory _ _,run_reals _ _⟩
  · intro p;cases p <;> simp [f,signCachePorts,run,applyAssignment,value,destination,planeColumn,cacheRunBase,signGroupArena,signCacheColumns,signCacheBias,signCachePlaneBase] <;> ring
  · intro p;cases p <;> simp [f,signCachePorts,run,applyAssignment,value,destination,planeBias,cacheRunBase,signGroupArena,signCacheBias,signCachePlaneBase] <;> ring
  all_goals simp [f,signCachePorts,run,applyAssignment,value,destination]
end NLARootBatch.Packed
end
