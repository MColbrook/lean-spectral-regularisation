module

public import SpectralRegularisation.Implementation.RootAssemblyQRPublishPackedPassWork
public import SpectralRegularisation.Implementation.RootAssemblyQRTriangularWordsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def publishCompletedQRColumn:Program:=sequenceProgram normalizeCompletedPass publishTriangularColumn

/-- A single fixed program at the completed two-pass ABI produces both
contiguous columns. The actual same d is used for q, its saved copy, and R. -/
theorem publish_completed_qr_column {n:ℕ} (s:MachineState) (j b:ℕ) (u:EuclideanSpace ℂ (Fin n))
    (start:s.pc=0) (bits:s.indices 178103=b) (dim:s.indices 178100=n) (rank:s.indices 178101=j)
    (source:s.indices 178152+2*n≤s.indices 31)
    (left:s.indices 178153+2*j≤s.indices 31) (right:s.indices 178151+2*j≤s.indices 31)
    (hre:∀ i:Fin n,s.memory (s.indices 178152+2*i.val)=(u i).re)
    (him:∀ i:Fin n,s.memory (s.indices 178152+2*i.val+1)=(u i).im)
    (away:(4/5:ℝ)*((2:ℝ)^b)⁻¹≤‖u‖) (cap:‖u‖≤4):
    ∃ (t:ℕ) (f:MachineState),
      let F:=s.indices 31
      let G:=F+2*n+2
      let d:=f.registers 14
      let q:EuclideanSpace ℂ (Fin n):=(d:ℂ)⁻¹ • u
      execute publishCompletedQRColumn t s=some f ∧ Halted publishCompletedQRColumn f ∧
      t≤22*n+18*j+552*b+340 ∧ 0<d ∧ ‖u‖≤d ∧ d≤(1+(((2:ℝ)^b)⁻¹)^10)*‖u‖ ∧
      f.indices 107=F ∧ f.indices 108=F+2*n ∧ f.indices 109=G ∧ f.indices 110=G+2*j ∧ f.indices 31=G+2*j+2 ∧
      (∀ i:Fin n,f.memory (F+2*i.val)=(q i).re ∧ f.memory (F+2*i.val+1)=(q i).im) ∧
      f.memory (F+2*n)=d ∧ f.memory (F+2*n+1)=0 ∧
      (∀ i:ℕ,i<2*j → f.memory (G+i)=s.memory (s.indices 178153+i)+s.memory (s.indices 178151+i)) ∧
      f.memory (G+2*j)=d ∧ f.memory (G+2*j+1)=0 ∧
      (∀ a:ℕ,a<F ∨ f.indices 31≤a → f.memory a=s.memory a) ∧
      (∀ (i : ℕ), 111 ≤ i → f.indices i=s.indices i) ∧ (∀ (i : ℕ), 18 ≤ i → f.registers i=s.registers i):=by
  obtain ⟨v,a,qr,hq,pq,dpos,dl,du,qp,dp,F,words,re,im,old,hi,regs⟩:=
    publish_completed_pass s b u start bits dim source hre him away cap
  have x₁:=hi 178153 (by decide)
  have x₂:=hi 178151 (by decide)
  obtain ⟨w,f,tr,ht,pr,rp,rd,Z,sum,dr,di,priorMemory,fi,fr⟩:=triangular_column_words {a with pc:=0} j rfl
    ((hi 178101 (by decide)).trans rank) (by change a.indices 178153+2*j≤a.indices 31;rw [x₁,F];omega)
    (by change a.indices 178151+2*j≤a.indices 31;rw [x₂,F];omega)
  change f.indices 109=a.indices 31 at rp
  change f.indices 110=a.indices 31+2*j at rd
  change f.indices 31=a.indices 31+2*j+2 at Z
  change f.memory (a.indices 31+2*j)=a.registers 14 at dr
  change f.memory (a.indices 31+2*j+1)=0 at di
  change ∀ i:ℕ,i<2*j → f.memory (a.indices 31+i)=a.memory (a.indices 178153+i)+a.memory (a.indices 178151+i) at sum
  change ∀ x:ℕ,x<a.indices 31 ∨ f.indices 31≤x → f.memory x=a.memory x at priorMemory
  rw [F] at rp rd Z dr di priorMemory
  rw [F,x₁,x₂] at sum
  have d:f.registers 14=a.registers 14:=fr 14 (by decide)
  refine ⟨_,_,execute_sequence normalizeCompletedPass publishTriangularColumn s a f v w qr hq tr,
    halted_sequence _ _ _ ht,by omega,d ▸ dpos,d ▸ dl,d ▸ du,(fi 107 (by decide) (by decide) (by decide)).trans qp,
    (fi 108 (by decide) (by decide) (by decide)).trans dp,rp,rd,Z,?_,?_,?_,?_,dr.trans d.symm,di,?_,?_,?_⟩
  all_goals dsimp only [relocateState]
  · intro i
    obtain ⟨x,y⟩:=words i
    have il:=i.isLt
    rw [d]
    exact ⟨(priorMemory _ (Or.inl (by omega))).trans x,(priorMemory _ (Or.inl (by omega))).trans y⟩
  · exact (priorMemory _ (Or.inl (by omega))).trans (re.trans d.symm)
  · exact (priorMemory _ (Or.inl (by omega))).trans im
  · intro i il
    rw [sum i il,old _ (Or.inl (by omega)),old _ (Or.inl (by omega))]
  · intro x hx
    have hh:=priorMemory x (by omega)
    exact hh.trans (old x (by omega))
  · intro i ii
    exact (fi i (by omega) (by omega) (by omega)).trans (hi i (by omega))
  · intro i ii
    exact (fr i (by omega)).trans (regs i ii)
end NLARootMixedQR
end
