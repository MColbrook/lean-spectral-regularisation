module

public import SpectralRegularisation.Implementation.RootBatchDirectoryStoreRealWork
public import SpectralRegularisation.Implementation.RootBatchFetchGroupDescriptorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLARootBatch.Packed NLABalancedRecoveryStageSequence NLANaturalIndexCode

def thinNaturalFields : List (ℕ×ℕ) := [(0,132700),(3,132707),(4,132708),(5,132709),(6,132710),(7,132751),(8,132754),(9,132780)]
def thinRealFields : List (ℕ×ℕ) := [(18,132733),(19,132734)]
def saveThinFields := sequenceProgram (storeNatFields thinNaturalFields) (storeRealFields thinRealFields)

theorem save_thin_fields (a : MachineState) (pc : a.pc=0) :
    ∃ f,execute saveThinFields 59 a=some f ∧ Halted saveThinFields f ∧
      (∀ x∈thinNaturalFields,f.memory (a.indices 133005+x.1)=(a.indices x.2:ℝ)) ∧
      (∀ x∈thinRealFields,f.memory (a.indices 133005+x.1)=a.registers x.2) ∧
      (∀ j,(∀ x∈thinNaturalFields,j≠a.indices 133005+x.1) →
        (∀ x∈thinRealFields,j≠a.indices 133005+x.1) → f.memory j=a.memory j) ∧
      (∀ k,132700≤k → f.indices k=a.indices k) ∧
      (∀ k,132700≤k → f.registers k=a.registers k) ∧ f.indices 31=a.indices 31 := by
  have np : ∀ x∈thinNaturalFields,132700≤x.2:=by decide +kernel
  have rp : ∀ x∈thinRealFields,132700≤x.2:=by decide +kernel
  have nb : ∀ x∈thinNaturalFields,x.1<15:=by decide +kernel
  have rb : ∀ x∈thinRealFields,15≤x.1:=by decide +kernel
  obtain ⟨g,eg,hg,wg,kg,ig,rg,tg⟩:=store_natural_directory thinNaturalFields a pc (by decide +kernel) np
  let c:={g with pc:=0}
  obtain ⟨f,ef,hf,wf,kf,ix,rx,ft⟩:=store_real_directory thinRealFields c rfl (by decide +kernel) rp
  have addr : c.indices 133005=a.indices 133005:=ig _ (by decide)
  refine ⟨_,execute_sequence _ _ _ _ _ _ _ eg hg ef,halted_sequence _ _ _ hf,?_,?_,?_,?_,?_,ft.trans tg⟩
  · intro x hx;apply Eq.trans (kf _ _) (wg x hx);intro y hy
    rw [addr];have h:=nb x hx;have h':=rb y hy;omega
  · intro x hx;have w:=wf x hx;rw [addr] at w;exact w.trans (rg _ (rp x hx))
  · intro j h h';apply Eq.trans (kf j _) (kg j h);intro y hy;rw [addr];exact h' y hy
  · intro k hk;exact (ix k hk).trans (ig k hk)
  · intro k hk;exact (rx k hk).trans (rg k hk)

theorem thin_fields_match_layout :
    (∀ x∈thinNaturalFields,x∈groupNaturalFields) ∧ (∀ x∈thinRealFields,x∈groupRealFields) ∧
      (∀ x∈groupNaturalFields,x∉thinNaturalFields → x.1∈[1,2,10,11,12,13,14]) ∧
      (∀ x∈groupRealFields,x∉thinRealFields → x.1∈[15,16,17,20]) := by decide +kernel
end NLARootBatch.ReferenceTransport
end
