module

public import SpectralRegularisation.Implementation.RootBatchTriangleScalarFieldsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLARootBatch.Packed NLARootBatch.TriangularPreparation NLABalancedRecoveryStageSequence NLARealRegisterFrames

def prepareThinPowers := sequenceProgram (qrParameterPower (.inl (2:ℚ)) 132702 132734)
  (sequenceProgram (qrParameterPower (.inl triangleRadixBase) 132702 132732)
    (qrParameterPower (.inr 132732) 132852 132733))

theorem prepare_thin_powers (s : MachineState) (pc : s.pc=0) (b rows : ℕ)
    (bits : s.indices 132702=b) (size : s.indices 132852=rows) :
    ∃ f,execute prepareThinPowers (6*b+3*rows+32) s=some f ∧ Halted prepareThinPowers f ∧
      f.registers 132734=groupScale b ∧ f.registers 132733=((2^(26*b):ℕ):ℝ)^rows ∧ f.memory=s.memory ∧
      (∀ k,k<178210 → f.indices k=s.indices k) ∧ (∀ k,178214≤k → f.indices k=s.indices k) := by
  obtain ⟨a,e,h,p,m,ix,re⟩:=qr_parameter_power s pc (.inl (2:ℚ)) 132702 132734 (by decide)
  let c:MachineState:={a with pc:=0}
  obtain ⟨g,u,j,r,n,iy,rr⟩:=qr_parameter_power c rfl (.inl triangleRadixBase) 132702 132732 (by decide)
  let d:MachineState:={g with pc:=0}
  obtain ⟨f,v,k,pow,mem,iz,rz⟩:=qr_parameter_power d rfl (.inr 132732) 132852 132733 (by decide)
  have exp : c.indices 132702=b:=(ix _ (by decide)).trans bits
  have count : d.indices 132852=rows:=(iy _ (by decide)).trans ((ix _ (by decide)).trans size)
  have radix : d.registers 132732=((2^(26*b):ℕ):ℝ):=r.trans (by rw [exp];exact triangle_radix_power b)
  have ex:=execute_sequence _ _ _ _ _ _ _ e h (execute_sequence _ _ _ _ _ _ _ u j v)
  rw [bits,exp,count] at ex
  change execute prepareThinPowers (3*b+10+1+(3*b+10+1+(3*rows+10))) s=_ at ex
  rw [show 3*b+10+1+(3*b+10+1+(3*rows+10))=6*b+3*rows+32 by omega] at ex
  refine ⟨_,ex,halted_sequence _ _ _ (halted_sequence _ _ _ k),?_,?_,mem.trans (n.trans m),?_,?_⟩
  · change f.registers 132734=groupScale b
    have eq : f.registers 132734=a.registers 132734:=(rz _ (by decide) (by decide)).trans (rr _ (by decide) (by decide))
    rw [eq,p,bits];simp [qrBaseValue,groupScale]
  · change f.registers 132733=_;simpa only [qrBaseValue,radix,count] using pow
  · intro k hk;exact (iz _ hk).trans ((iy _ hk).trans (ix _ hk))
  · intro k hk;exact execute_keeps_large_indices prepareThinPowers 178214 _ s _
        (by unfold programIndexWritesBelow;decide +kernel) ex k hk
end NLARootBatch.ReferenceTransport
end
