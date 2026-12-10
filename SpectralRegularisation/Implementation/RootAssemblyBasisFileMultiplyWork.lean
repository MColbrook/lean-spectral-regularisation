module


public import SpectralRegularisation.Implementation.RootAssemblyBasisFileCoreWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyBasisFile
open DeterministicSpectralRegularisation NLARootAssemblyBasisWrite NLAMatrixMemoryRefinement

theorem key_high (i:Cell):60600≤key i:=by dsimp [key];omega

theorem ordered_room {n base:ℕ} {s:MachineState} (layout:Layout n base s) (i j:Cell) (later:i<j):
    s.indices (key i)+2*(s.indices 150082*s.indices 150082)≤s.indices (key j):=by
  rw [layout.pointers,layout.pointers,layout.dimension]
  have sep:=slot_room base n i.val j.val later
  omega

def multiply (a b d:Cell):=product (key a) (key b) (key d)
def times {n:ℕ} (a b d:Cell) (M:File n):File n:=Function.update M d (M a*M b)

/-- A full matrix product writes its designated square and preserves the
other 31 matrix slots used by the parent-assembly calculation. -/
theorem multiply_runs (n base:ℕ) (a b d:Cell) (ad:a<d) (bd:b<d):
    Runs n base (multiply a b d) (50*(n+1)^3+7) (times a b d):=by
  intro s setup
  have hn:=setup.dimension
  subst n
  let n:=s.indices 150082
  obtain ⟨f,ex,hf,value,frame,idx,reg⟩:=square_real_frame (key a) (key b) (key d) s
    (le_trans (by decide : 47200≤60600) (key_high a))
    (le_trans (by decide : 47200≤60600) (key_high b))
    (le_trans (by decide : 47200≤60600) (key_high d))
    (ordered_room setup a d ad) (ordered_room setup b d bd)
  simp only [setup.pointers] at value frame
  obtain ⟨file,external⟩:=one_write s f d _ value frame
  refine ⟨_,_,ex,hf,?_,file,external,fun i hi=>idx i (by omega),fun i hi=>reg i (by omega)⟩
  have cost:=NLARootSeedOrdinaryMatrixProduct.squareClock_le (s.indices 150082)
  omega

/-- Two ordinary square products compute the padded numerator of the
cross correction from the stored left basis, parent matrix and child basis. -/
theorem numerator_runs (n base:ℕ) :
    Runs n base (NLABalancedRecoveryStageSequence.sequenceProgram (multiply 1 4 8) (multiply 8 2 9))
      ((50*(n+1)^3+7)+1+(50*(n+1)^3+7)) (times 8 2 9 ∘ times 1 4 8):=
  compose (multiply_runs n base 1 4 8 (by decide) (by decide))
    (multiply_runs n base 8 2 9 (by decide) (by decide))

theorem numerator_value {n:ℕ} (M:File n):
    ((times 8 2 9 ∘ times 1 4 8) M) 9=M 1*M 4*M 2:=by
  simp [times,Function.update_apply]

end NLARootAssemblyBasisFile
end
