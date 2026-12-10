module

public import SpectralRegularisation.Implementation.RootAssemblyQRDenseCopyWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def copyBothFactors:Program:=sequenceProgram (copyFactorColumn false) (copyFactorColumn true)

structure CopiedFactors (n k:ℕ) (s f:MachineState):Prop where
  q:∀ i:ℕ,i<2*n → f.memory (denseStart (s.indices 178110) n k+i)=s.memory (s.indices 107+i)
  r:∀ i:ℕ,i<2*(k+1) → f.memory (denseStart (s.indices 178111) n k+i)=s.memory (s.indices 109+i)
  outside:∀ a:ℕ,(a<denseStart (s.indices 178110) n k ∨ denseStart (s.indices 178110) n k+2*n≤a) →
    (a<denseStart (s.indices 178111) n k ∨ denseStart (s.indices 178111) n k+2*(k+1)≤a) → f.memory a=s.memory a
  frontier:f.indices 31=s.indices 31
  high:∀ (i : ℕ), 95 ≤ i → f.indices i=s.indices i
  reals:∀ (i : ℕ), 9 ≤ i → f.registers i=s.registers i

theorem copy_both_factors {n k:ℕ} (next:k<n) (s:MachineState) (pc:s.pc=0) (dim:s.indices 178100=n) (rank:s.indices 178101=k)
    (sep:s.indices 178110+denseSize n≤s.indices 178111) (old:s.indices 178111+denseSize n≤s.indices 107)
    (ord:s.indices 107+2*n≤s.indices 109):
    ∃ (t:ℕ) (f:MachineState),execute copyBothFactors t s=some f ∧ Halted copyBothFactors f ∧
      t≤12*n+12*(k+1)+31 ∧ CopiedFactors n k s f:=by
  let Q:=denseStart (s.indices 178110) n k
  let R:=denseStart (s.indices 178111) n k
  have qend:Q+2*n≤s.indices 178111:=(dense_column_end next _).trans sep
  have rend:R+2*n≤s.indices 107:=(dense_column_end next _).trans old
  have rbase:s.indices 178111≤R:=by simp [R,denseStart]
  have qcount:copyCount false s=n:=by simp [copyCount,dim]
  have qwhere:targetColumn false s=Q:=by simp [targetColumn,bankPointer,rank,dim,Q]
  obtain ⟨t,a,qr,qh,qt,qw,qo,qf,qi,qreg⟩:=copy_factor_column false s pc (by
    rw [qwhere,qcount];change Q+2*n≤s.indices 107;omega)
  rw [qcount,qwhere] at qw qo
  rw [qcount] at qt
  change ∀ i:ℕ,i<2*n → a.memory (Q+i)=s.memory (s.indices 107+i) at qw
  let z:MachineState:={a with pc:=0}
  have rcount:copyCount true z=k+1:=by simp [z,copyCount,qi 178101 (by decide),rank]
  have rwhere:targetColumn true z=R:=by simp [z,targetColumn,bankPointer,qi 178111 (by decide),qi 178101 (by decide),qi 178100 (by decide),rank,dim,R]
  have rs:z.indices (stagingPointer true)=s.indices 109:=qi 109 (by decide)
  obtain ⟨u,f,rr,rh,rt,rwds,ro,rf,ri,rreg⟩:=copy_factor_column true z rfl (by rw [rwhere,rcount,rs];omega)
  rw [rwhere,rcount,rs] at rwds
  rw [rwhere,rcount] at ro
  rw [rcount] at rt
  refine ⟨_,_,execute_sequence _ _ s a f t u qr qh rr,halted_sequence _ _ _ rh,by omega,?_⟩
  refine ⟨?_,?_,?_,rf.trans qf,fun i hi=>(ri i hi).trans (qi i hi),fun i hi=>(rreg i hi).trans (qreg i hi)⟩
  · intro i hi
    exact (ro _ (Or.inl (by omega))).trans (qw i hi)
  · intro i hi
    exact (rwds i hi).trans (qo _ (Or.inr (by omega)))
  · intro a ha hb
    exact (ro _ hb).trans (qo _ ha)
end NLARootMixedQR
end
