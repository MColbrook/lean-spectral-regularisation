module


public import SpectralRegularisation.Implementation.RootAssemblyBasisMatrixMoveWork
public import SpectralRegularisation.Implementation.RootAssemblyBasisFileLayoutWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyBasisFile
open DeterministicSpectralRegularisation NLARootAssemblyBasisWrite NLAMatrixMemoryRefinement NLABalancedRecoveryStageSequence

theorem untouched_square (n a b:ℕ) (g s:MachineState)
    (room:a+2*(n*n)≤b ∨ b+2*(n*n)≤a)
    (frame:∀ z,z<b ∨ b+2*(n*n)≤z → g.memory z=s.memory z):
    readMatrix g.memory a n=readMatrix s.memory a n:=by
  ext i j
  rw [NLARootSeedDualRowsMeaning.readMatrix_entry,NLARootSeedDualRowsMeaning.readMatrix_entry]
  have low:=NLAMatrixMemoryRefinement.rowMajor_lt n i.val j.val i.isLt j.isLt
  rw [Nat.mul_comm n i.val] at low
  apply congrArg₂ Complex.mk <;> apply frame <;> rcases room with h|h <;> omega

def publishBases:=sequenceProgram (moveAt (key 14) 150136) (moveAt (key 15) 150137)

/-- Return both calculated square matrices to their adjacent public-packet
positions, preserving all preceding parent matrix and eigenvalue words. -/
theorem publish_bases {n base:ℕ} (s:MachineState) (layout:Layout n base s)
    (next:s.indices 150137=s.indices 150136+2*(n*n)) (room:s.indices 150137+2*(n*n)≤base):
    ∃ t f,execute publishBases t {s with pc:=0}=some f ∧ Halted publishBases f ∧
      t≤24*(n*n)+27 ∧
      readMatrix f.memory (s.indices 150136) n=contents n base s 14 ∧
      readMatrix f.memory (s.indices 150137) n=contents n base s 15 ∧
      (∀ z,z<s.indices 150136 ∨ s.indices 150137+2*(n*n)≤z → f.memory z=s.memory z) ∧
      (∀ i,47200≤ i → f.indices i=s.indices i) ∧ (∀ i,9≤ i → f.registers i=s.registers i):=by
  have above (i:Cell):base≤s.indices (key i):=by rw [layout.pointers];simp [slot]
  have source1:=above (14:Cell)
  have source2:=above (15:Cell)
  obtain ⟨t,g,ex,hg,ct,one,frame,idx,real⟩:=move_at (key 14) 150136 s (by decide) (by decide)
    (Or.inl (by rw [layout.dimension];omega))
  have gn:g.indices 150082=n:=(idx _ (by decide)).trans layout.dimension
  have gx:g.indices (key 15)=s.indices (key 15):=idx _ (by decide)
  have gd:g.indices 150137=s.indices 150137:=idx _ (by decide)
  obtain ⟨u,f,ey,hf,cu,two,fr,id,re⟩:=move_at (key 15) 150137 g (by decide) (by decide)
    (Or.inl (by rw [gn,gd,gx];omega))
  have full:=execute_sequence _ _ {s with pc:=0} g f _ _ ex hg ey
  have M1:readMatrix g.memory (s.indices 150136) n=contents n base s 14:=by
    change readMatrix g.memory (s.indices 150136) n=readMatrix s.memory (slot base n 14) n
    change readMatrix g.memory (s.indices 150136) (s.indices 150082)=readMatrix s.memory (s.indices (key 14)) (s.indices 150082) at one
    rw [layout.dimension,layout.pointers] at one
    exact one
  have frame1:∀ z,z<s.indices 150136 ∨ s.indices 150136+2*(n*n)≤z → g.memory z=s.memory z:=by
    simpa only [layout.dimension] using frame
  have frame2:∀ z,z<s.indices 150137 ∨ s.indices 150137+2*(n*n)≤z → f.memory z=g.memory z:=by
    simpa only [gn,gd] using fr
  have M2:readMatrix f.memory (s.indices 150137) n=readMatrix g.memory (s.indices (key 15)) n:=by
    change readMatrix f.memory (g.indices 150137) (g.indices 150082)=readMatrix g.memory (g.indices (key 15)) (g.indices 150082) at two
    rw [gn,gd,gx] at two
    exact two
  have preserved:=untouched_square n (s.indices (key 15)) (s.indices 150136) g s (Or.inr (by omega)) frame1
  have bound1:t≤12*(n*n)+13:=by simpa only [layout.dimension] using ct
  have bound2:u≤12*(n*n)+13:=by simpa only [gn] using cu
  refine ⟨_,_,full,halted_sequence _ _ _ hf,by omega,?_,?_,?_,?_,?_⟩
  · exact (untouched_square n _ _ f g (Or.inl next.ge) frame2).trans M1
  · change readMatrix f.memory (s.indices 150137) n=contents n base s 15
    rw [M2,preserved,layout.pointers];rfl
  · intro z hz
    exact (frame2 _ (by rcases hz with h|h <;> omega)).trans (frame1 _ (by rcases hz with h|h <;> omega))
  · intro i hi;exact (id i hi).trans (idx i hi)
  · intro i hi;exact (re i hi).trans (real i hi)

end NLARootAssemblyBasisFile
end
