module

public import SpectralRegularisation.Implementation.RootAssemblyMomentGramCachePrepareWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentGramCacheAdjointWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentGramCacheResidentWork
public import SpectralRegularisation.Implementation.RootAssemblyRResidentLocationsWork
public import SpectralRegularisation.Implementation.RootBatchResidentRTariffWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.Packed
  NLARootBatch.TriangularPreparation
theorem prepare_gram_with_arena (left:Bool) (s:MachineState) (pc:s.pc=0) (n b:ℕ)
    (R:ℕ→ℕ→ℂ) (n2:2≤n) (hb:1≤b) (budget:(2*n)^4≤2^b)
    (dim:s.indices 180000=n) (bits:s.indices 186202=b)
    (live:s.indices (gramRBank left)+2*(n*n)≤s.indices 31)
    (input:∀ i<n,∀ j<n,NLAPolynomialDegree.readComplex s.memory (s.indices (gramRBank left)) (j*n+i)=R i j)
    (bound:∀ i<n,∀ j<n,‖R i j‖≤4):
    ∃ t f,execute (prepareGramBank left) t s=some f ∧ Halted (prepareGramBank left) f ∧
      t≤49*(n*n)+56+800*n*n*b ∧ GramResident n b (f.indices 31) R f ∧
      s.indices 31≤f.indices 31 ∧ f.indices 31=s.indices 31+6*(n*n)+4*n ∧ f.indices 186200=n ∧ f.indices 186201=s.indices (gramRBank left) ∧
      (∀ x,x<s.indices 31 → f.memory x=s.memory x) ∧
      (∀ i : ℕ, 186000 ≤ i → i < 186128 → f.indices i=s.indices i ∧ f.registers i=s.registers i) ∧
      f.indices 186202=b :=by
  obtain ⟨t,a,step,ha,spent,N,D,M,S,A,B,top,nword,rword,adj,old,ix,reg⟩:=
    conjugate_gram_operand left s pc n b dim bits live
  let c:MachineState:={a with pc:=0}
  have raw (i:ℕ) (hi:i<n) (j:ℕ) (hj:j<n):
      NLAPolynomialDegree.readComplex c.memory (s.indices 31) (i*n+0+j)=star (R (0+j) i):=by
    simp only [Nat.add_zero,Nat.zero_add]
    exact (adj i hi j hj).trans (congrArg star (input j hj i hi))
  obtain ⟨u,f,run,halt,cost,hR,old2,ix2,reg2,loc⟩:=prepare_resident_r_locations c rfl n n n 0
    (s.indices 31) b N D M S A B le_rfl (by omega)
    (show s.indices 31+2*(n*n)≤a.indices 31 by omega) n2 budget (fun i j=>star (R j i)) raw
    (by intro i hi j hj;simp [norm_star];exact bound j hj i hi)
  have rate:=resident_r_block_clock n n b (by omega) (by omega) hb
  have r:GramResident n b (f.indices 31) R f:=by
    have active:ResidentR f n b n n (gramPlane R):=by
      change ResidentR f n b n n (fun p i j=>complexPlane p (star (R j i)/4))
      simpa only [Nat.zero_add] using hR
    exact ⟨active,active.cs,active.bs,le_rfl⟩
  have grow:s.indices 31≤f.indices 31:=by
    have q:=loc.frontier
    change f.indices 31=a.indices 31+2*0+2*(n*n)+2*(n*n+n+n) at q;omega
  have heap:f.indices 31=s.indices 31+6*(n*n)+4*n:=by
    have e:=loc.frontier
    change f.indices 31=a.indices 31+2*0+2*(n*n)+2*(n*n+n+n) at e
    rw [e,top];ring
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ step ha run,halted_sequence _ _ _ halt,?_,r.move le_rfl (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl),grow,heap,
    (ix2 _ (by decide)).trans nword,(ix2 _ (by decide)).trans rword,?_,?_,?_⟩
  · change t+1+u≤_
    change _ ≤ 800*n*n*b at rate
    exact Nat.add_le_add (by omega : t+1≤49*(n*n)+56) (cost.trans rate)
  · intro x hx;exact (old2 x (show x<a.indices 31 by omega)).trans (old x hx)
  · intro i lo hi
    exact ⟨(ix2 i (by omega)).trans (ix i (by omega) (by simp;omega)),(reg2 i (by omega)).trans (reg i (by omega))⟩
  · exact (ix2 _ (by decide)).trans ((ix _ (by decide) (by decide)).trans bits)
end NLARootBatch.MomentConstruction
end
