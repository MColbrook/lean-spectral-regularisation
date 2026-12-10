module

public import SpectralRegularisation.Implementation.RootBatchExactHeadConjugateFieldWork
public import SpectralRegularisation.Implementation.RootBatchCofactorPairToAbsoluteSourcesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.ExactHead
open NLAResolventVectorAlgebra Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLAResolventTrueVectors
  NLARootGeneralCandidate NLARootBatch.Gather NLARootBatch.Pairing NLAFFTClientCauchyDenseCanonicalData NLAFFTClientResolventStoredSourceData
def actualRightC {n r l:ℕ} (D:SourceData n r l) (z:Fin n→ℂ) (pick:Selected D z):Matrix (Fin r) (Fin n) ℂ:=
  fun k i=>(rightSmall D.eigenvals (z i) D.Q D.F D.S).adjugate k (pick.rc i)
def actualLeftC {n r l:ℕ} (D:SourceData n r l) (z:Fin n→ℂ) (pick:Selected D z):Matrix (Fin l) (Fin n) ℂ:=
  fun k i=>star ((leftSmall D.eigenvals (z i) D.Q D.F D.S).adjugate (pick.lr i) k)
def rightCoeffs:=transposeField 181210 187200 113711 187412
theorem raw_right_coefficients {n r l:ℕ} (D:SourceData n r l) (z:Fin n→ℂ) (pick:Selected D z) (a:MachineState)
    (pc:a.pc=0) (dim:a.indices 187200=n) (raw:AbsoluteAdjugateSources D z pick a):∃ t f,
    execute rightCoeffs t a=some f ∧ Halted rightCoeffs f ∧ t≤21*(r*n+n+1)+20 ∧
    f.indices 187412=a.indices 31+2*n ∧ f.indices 31=f.indices 187412+2*(r*n) ∧
    rawMatrix f.memory (f.indices 187412) n r=(actualRightC D z pick).transpose ∧ (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧
    ∀ k,3260≤k → k∉[187180,187181,187182,187183,187412] → f.indices k=a.indices k:=by
  obtain ⟨t,f,go,h,price,out,front,mat,mem,idx,_⟩:=transpose_field r n (a.indices 113711) 187412 a pc 181210 187200 113711
    (by intro k hk;simp only [List.mem_cons,List.not_mem_nil,or_false] at hk ⊢;omega) (by decide) raw.rightWidth dim rfl raw.rawR
  have eq:rawMatrix a.memory (a.indices 113711) r n=actualRightC D z pick:=by funext k i;exact raw.R k i
  exact ⟨t,f,go,h,price,out,by rw [out];exact front,mat.trans (congrArg Matrix.transpose eq),mem,idx⟩
theorem raw_left_coefficients {n r l:ℕ} (D:SourceData n r l) (z:Fin n→ℂ) (pick:Selected D z) (a:MachineState)
    (pc:a.pc=0) (dim:a.indices 187200=n) (raw:AbsoluteAdjugateSources D z pick a):∃ t f,
    execute (conjugateField true) t a=some f ∧ Halted (conjugateField true) f ∧ t≤37*(n*l)+20 ∧
    f.indices 187412=a.indices 31 ∧ f.indices 31=f.indices 187412+2*(n*l) ∧
    rawMatrix f.memory (f.indices 187412) n l=(actualLeftC D z pick).transpose ∧ (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧
    ∀ k,116100≤k → k∉[187424,187425,187426,187412] → f.indices k=a.indices k:=by
  have ex:=conjugate_field true a pc
  simp only [↓reduceIte,dim,raw.leftWidth,conjOutput] at ex
  obtain ⟨t,f,go,h,price,out,front,word,frame,idx,_⟩:=ex raw.rawL
  refine ⟨t,f,go,h,price,out,by rw [out];exact front,?_,frame,idx⟩
  ext i k;change NLAPolynomialDegree.readComplex f.memory (f.indices 187412) (i.val*l+k.val)=_
  have fit:i.val*l+k.val<n*l:=by
    have m:=Nat.mul_le_mul_right l (show i.val+1≤n from i.isLt)
    rw [Nat.add_mul,one_mul] at m
    omega
  rw [word _ fit]
  exact congrArg star (raw.L i k)
theorem conjugate_target_nodes {n:ℕ} (z:Fin n→ℂ) (a:MachineState) (pc:a.pc=0) (dim:a.indices 187200=n)
    (space:a.indices 113707+2*n≤a.indices 31) (values:vectorWords n a.memory (a.indices 113707)=z):∃ t f,
    execute (conjugateField false) t a=some f ∧ Halted (conjugateField false) f ∧ t≤37*n+20 ∧
    f.indices 187413=a.indices 31 ∧ f.indices 31=f.indices 187413+2*n ∧
    vectorWords n f.memory (f.indices 187413)=(fun i=>star (z i)) ∧ (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧
    ∀ k,116100≤k → k∉[187424,187425,187426,187413] → f.indices k=a.indices k:=by
  have ex:=conjugate_field false a pc
  simp only [Bool.false_eq_true,↓reduceIte,dim,conjOutput] at ex
  obtain ⟨t,f,go,h,price,out,front,word,frame,idx,_⟩:=ex space
  refine ⟨t,f,go,h,price,out,by rw [out];exact front,?_,frame,idx⟩
  funext i;exact (word i.val i.isLt).trans (congrArg star (congrFun values i))
end NLARootBatch.ExactHead
end
