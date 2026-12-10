module

public import SpectralRegularisation.Implementation.RootBatchRankBlockGatherWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace NLARootBatch.RankStorage
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence

def moveGathered := sequenceProgram (gatherBlocks compactFields) (copyBlock 194072 194070 194071)

theorem move_gathered (s : MachineState) (pc : s.pc = 0)
    (bounds : ∀ x∈compactFields,s.indices x.1+s.indices x.2 ≤ s.indices 31)
    (low : s.indices 194070 ≤ s.indices 31)
    (size : s.indices 194071 = gatherSize s.indices compactFields)
    (tmp : s.indices 194072=s.indices 31+s.indices 194071)
    (cursor : s.indices 194074=s.indices 194072) :
    ∃ t f, execute moveGathered t s=some f ∧ Halted moveGathered f ∧
      t ≤ 12*s.indices 194071+138 ∧
      (∀ x∈compactFields, ∀ j, j<s.indices x.2 →
        f.memory (s.indices 194070+publishedOffset s.indices x.1 compactFields+j)=s.memory (s.indices x.1+j)) ∧
      (∀ j, j<s.indices 194070 → f.memory j=s.memory j) ∧
      (∀ i : ℕ, 20 ≤ i → i ≠ 194074 → f.indices i=s.indices i) ∧
      ∀ i : ℕ, 9 ≤ i → f.registers i=s.registers i := by
  have shape : ∀ x∈compactFields,20 ≤ x.1 ∧ x.1≠194074 ∧ 20 ≤ x.2 ∧ x.2≠194074 := by
    decide +kernel
  obtain ⟨u,b,first,halt,price,allWords,_,outside,indices,reals⟩ :=
    gather_blocks compactFields s.indices s.memory (s.indices 31) (fun x hx=>by
      obtain ⟨a,c,d,e⟩:=shape x hx
      exact ⟨a,c,d,e,bounds x hx⟩) s pc (by rw [cursor,tmp];omega) (fun _ _=>rfl) (fun _ _=>⟨rfl,rfl⟩)
  let a : MachineState := {b with pc:=0}
  have src : a.indices 194072=s.indices 194072 := indices _ (by decide) (by decide)
  have dst : a.indices 194070=s.indices 194070 := indices _ (by decide) (by decide)
  have total : a.indices 194071=s.indices 194071 := indices _ (by decide) (by decide)
  obtain ⟨v,f,second,stopped,cost,copied,ext,kept,vals⟩ :=
    copy_block (src:=194072) (dst:=194070) (len:=194071) (by decide) (by decide) (by decide) a rfl
      (Or.inl (by rw [src,dst,total,tmp];omega))
  rw [dst,total,src] at copied
  rw [dst,total] at ext
  rw [total] at cost
  have distinct : (compactFields.map Prod.fst).Nodup := by decide +kernel
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ first halt second,halted_sequence _ _ _ stopped,?_,?_,?_,?_,?_⟩
  · have steps : compactFields.length=9 := rfl
    rw [steps,←size] at price
    omega
  · intro x hx j hj
    change f.memory (s.indices 194070 + publishedOffset s.indices x.1 compactFields + j)=_
    have cap:=offset_and_width distinct hx (p:=s.indices)
    let off:=publishedOffset s.indices x.1 compactFields
    have hcopy:=copied (off+j) (by dsimp [off];omega)
    have hword:=gathered_inside allWords distinct hx j hj
    rw [cursor] at hword
    simpa only [a,off,Nat.add_assoc] using hcopy.trans (by simpa only [a,off,Nat.add_assoc] using hword)
  · intro j hj
    exact (ext j (Or.inl hj)).trans (outside j (Or.inl (by rw [cursor,tmp];omega)))
  · intro i hi ne;exact (kept i hi).trans (indices i hi ne)
  · intro i hi;exact (vals i hi).trans (reals i hi)
end NLARootBatch.RankStorage
end
