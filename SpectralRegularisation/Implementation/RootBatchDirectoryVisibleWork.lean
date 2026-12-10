module

public import SpectralRegularisation.Implementation.RootBatchFetchGroupDescriptorWork
public import SpectralRegularisation.Implementation.RootBatchRawCofactorScaleWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
open Classical

/-- The state described by one occupied group's actual directory words. Its
small scratch registers have no role in the mathematical input interface. -/
def directoryView (a : MachineState) (q : ℕ→ℕ) : MachineState :=
  {a with pc:=0
          indices:=fun k=>if k=132752 then 0 else if k=132758 then 1 else
                    if h : ∃ o,(o,k)∈groupNaturalFields then q (choose h) else a.indices k
          registers:=fun k=>if h : ∃ o,(o,k)∈groupRealFields then a.memory (a.indices 133005+choose h) else a.registers k}

structure GroupVisible (a f : MachineState) : Prop where
  memory : f.memory=a.memory
  front : f.indices 31=a.indices 31
  indices : ∀ k,132700≤k → f.indices k=a.indices k
  registers : ∀ k,132700≤k → f.registers k=a.registers k
  panel : ∀ left,f.indices (selectedPanel left)=a.indices (selectedPanel left)

theorem fetch_visible_group (a : MachineState) (pc : a.pc=0) (q : ℕ→ℕ)
    (natWords : ∀ x∈groupNaturalFields,a.memory (a.indices 133005+x.1)=(q x.1:ℝ)) :
    ∃ t f,execute fetchGroup t a=some f ∧ Halted fetchGroup f ∧ t≤(groupNaturalFields.map (fieldClock q)).sum+34 ∧
      GroupVisible (directoryView a q) f := by
  classical
  obtain ⟨t,f,go,hh,ct,inds,regs,zero,one,front,mem,_,other,realOther⟩:=fetch_group_fields a pc q natWords
  refine ⟨t,f,go,hh,ct,mem,?_,?_,?_,?_⟩
  · simpa [directoryView,show ¬∃ o,(o,31)∈groupNaturalFields by simp [groupNaturalFields]] using front
  · intro k hk
    by_cases z : k=132752
    · subst k;simpa [directoryView] using zero
    by_cases u : k=132758
    · subst k;simpa [directoryView] using one
    by_cases h : ∃ o,(o,k)∈groupNaturalFields
    · simpa [directoryView,z,u,h] using inds (choose h,k) (choose_spec h)
    · have out : k∉groupNaturalFields.map Prod.snd:=by
        intro yes;obtain ⟨⟨i,j⟩,hm,eq⟩:=List.mem_map.mp yes;exact h ⟨i,eq ▸ hm⟩
      simpa [directoryView,z,u,h] using other k hk out z u
  · intro k hk
    by_cases h : ∃ o,(o,k)∈groupRealFields
    · simpa [directoryView,h] using regs (choose h,k) (choose_spec h)
    · have out : k∉groupRealFields.map Prod.snd:=by
        intro yes;obtain ⟨⟨i,j⟩,hm,eq⟩:=List.mem_map.mp yes;exact h ⟨i,eq ▸ hm⟩
      simpa [directoryView,h] using realOther k hk out
  · intro left
    have keep : f.indices (selectedPanel left)=a.indices (selectedPanel left):=by
      apply execute_keeps_index _ _ _ _ _ _ go;cases left <;> unfold programKeepsIndex <;> decide +kernel
    cases left <;> simpa [directoryView,selectedPanel,groupNaturalFields] using keep
end NLARootBatch.Packed
end
