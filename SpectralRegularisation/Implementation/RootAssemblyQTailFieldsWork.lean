module

public import SpectralRegularisation.Implementation.RootBatchDirectoryStoreRealWork
public import SpectralRegularisation.Implementation.RootBatchFetchGroupDescriptorWork
public import SpectralRegularisation.Implementation.RootBatchTwoDescriptorArenasWork
public import SpectralRegularisation.Implementation.RootBatchMatrixPlaneSetupWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.FinalQ
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
  NLARootBatch.TriangularPreparation NLARootBatch.Packed

def natSource : ℕ → ℕ
  | 0 => 132852 | 1 => 132853 | 2 => 132702 | 3 => 132870 | 4 => 132871
  | 5 => 132872 | 6 => 132873 | _ => 183042
def realSource : ℕ → ℕ
  | 15 => 132730 | 16 => 132731 | 17 => 132732 | 18 => 132817 | _ => 132730

def tailNats : List (ℕ×ℕ) := groupNaturalFields.map fun x => (x.1,natSource x.1)
def tailReals : List (ℕ×ℕ) := groupRealFields.map fun x => (x.1,realSource x.1)
def tailAddress (left : Bool) (s : MachineState) := s.indices (descriptorArenaPort left)+21*s.indices 180012
def tailSelect (left : Bool) : List Assignment := [.literal 183042 0,.literal 183043 21,
  .mul 183044 180012 183043,.add 133005 (descriptorArenaPort left) 183044]

theorem tail_select (left : Bool) (a : MachineState) (pc : a.pc=0) :
    ∃ f,execute (program (tailSelect left)) 4 a=some f ∧ Halted (program (tailSelect left)) f ∧
      f.indices 133005=tailAddress left a ∧ f.indices 183042=0 ∧ f.registers=a.registers ∧ f.memory=a.memory ∧
      ∀ k,k∉[183042,183043,183044,133005] → f.indices k=a.indices k := by
  obtain ⟨go,hh,_⟩:=program_correct (tailSelect left) a pc
  refine ⟨_,go,hh,?_,?_,run_reals _ _,run_memory _ _,?_⟩
  · cases left <;> simp [tailAddress,tailSelect,descriptorArenaPort,run,applyAssignment,destination,value,Nat.mul_comm]
  · cases left <;> simp [tailSelect,descriptorArenaPort,run,applyAssignment,destination,value]
  · intro k outside;apply run_index_outside;intro u hu eq;apply outside
    have mem:=List.mem_map.mpr ⟨u,hu,eq.symm⟩
    simpa [tailSelect,destination] using mem

def saveTail := sequenceProgram (storeNatFields tailNats) (storeRealFields tailReals)

theorem save_tail (a : MachineState) (pc : a.pc=0) :
    ∃ t f, execute saveTail t a=some f ∧ Halted saveTail f ∧ t≤130 ∧
      (∀ x∈groupNaturalFields,f.memory (a.indices 133005+x.1)=(a.indices (natSource x.1):ℝ)) ∧
      (∀ x∈groupRealFields,f.memory (a.indices 133005+x.1)=a.registers (realSource x.1)) ∧
      (∀ y,y<a.indices 133005 ∨ a.indices 133005+21≤y → f.memory y=a.memory y) ∧
      (∀ k,132700≤k → f.indices k=a.indices k) ∧ f.indices 31=a.indices 31 ∧
      (∀ k,132700≤k → f.registers k=a.registers k) := by
  obtain ⟨g,e,h,w,old,ix,rr,fr⟩:=store_natural_directory tailNats a pc (by decide +kernel) (by decide +kernel)
  let c:MachineState:={g with pc:=0}
  obtain ⟨f,E,H,W,Old,Ix,Rr,Fr⟩:=store_real_directory tailReals c rfl (by decide +kernel) (by decide +kernel)
  have ptr:c.indices 133005=a.indices 133005:=ix _ (by decide)
  have un (x:ℕ×ℕ) (hx:x∈groupNaturalFields) : (x.1,natSource x.1)∈tailNats:=List.mem_map.mpr ⟨x,hx,rfl⟩
  have ur (x:ℕ×ℕ) (hx:x∈groupRealFields) : (x.1,realSource x.1)∈tailReals:=List.mem_map.mpr ⟨x,hx,rfl⟩
  have small : ∀ x∈groupNaturalFields,x.1<15:=by decide +kernel
  have large : ∀ x∈tailReals,15≤x.1 ∧ x.1<21:=by decide +kernel
  have low : ∀ x∈tailNats,x.1<15:=by decide +kernel
  have reg : ∀ x∈groupRealFields,132700≤realSource x.1:=by decide +kernel
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ e h E,halted_sequence _ _ _ H,by decide +kernel,?_,?_,?_,fun k hk=>(Ix k hk).trans (ix k hk),Fr.trans fr,fun k hk=>(Rr k hk).trans (rr k hk)⟩
  · intro x hx
    apply (Old _ ?_).trans (w _ (un x hx));intro z hz
    rw [ptr];have := large z hz;have := small x hx;omega
  · intro x hx
    have eq:=W _ (ur x hx)
    rw [ptr] at eq
    exact eq.trans (rr _ (reg x hx))
  · intro y hy;apply (Old y ?_).trans (old y ?_)
    · intro z hz;rw [ptr];have := large z hz;omega
    · intro z hz;have := low z hz;omega
end NLARootBatch.FinalQ
end
