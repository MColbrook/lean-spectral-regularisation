module

public import SpectralRegularisation.Implementation.RootAssemblyGrowingSmallCoreWork
public import SpectralRegularisation.Implementation.RootAssemblyGrowingCompactedPairCoreWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace NLARootBatch.FactoredPerturbation
open Matrix DeterministicSpectralRegularisation NLAFFTClientCauchyDenseCanonicalData NLALocalIterationLowNumeratorFactorization
open scoped Matrix.Norms.L2Operator

structure StoredFactorization {n:ℕ} (M:CMatrix n) (r l:ℕ) (Q:Matrix (Fin n) (Fin r) ℂ)
    (F:Matrix (Fin r) (Fin l) ℂ) (S:Matrix (Fin n) (Fin l) ℂ) (s:MachineState):Prop where
  rword:s.indices 184020=r
  lword:s.indices 132853=l
  qwords:rawMatrix s.memory (s.indices 184021) n r=Q
  fwords:rawMatrix s.memory (s.indices 184205) r l=F
  swords:rawMatrix s.memory (s.indices 132854) n l=S
  qspan:s.indices 184021+2*n*r≤s.indices 31
  fspan:s.indices 184205+2*r*l≤s.indices 31
  sspan:s.indices 132854+2*n*l≤s.indices 31
  rle:r≤n
  lle:l≤n
  matrix:M=Q*F*Sᴴ
  qGram:Qᴴ*Q=diagonal (fun i=>(columnSquare Q i:ℂ))
  sGram:Sᴴ*S=diagonal (fun i=>(columnSquare S i:ℂ))
  qLower:∀ i,(1/4:ℝ)≤columnSquare Q i
  sLower:∀ i,(1/4:ℝ)≤columnSquare S i
  qNorm:‖Q‖≤1
  sNorm:‖S‖≤1
  coreNorm:‖F‖≤4*‖M‖

theorem stored_core_of_compacted {n k:ℕ} (U V:Matrix (Fin n) (Fin k) ℂ) (K:Matrix (Fin k) (Fin k) ℂ)
    (s:MachineState) (pc:s.pc=0) (width:s.indices 184001=k)
    (right:ThinFactor U (s.indices 184020) (s.indices 184021) (s.indices 184022) s)
    (left:ThinFactor V (s.indices 132853) (s.indices 132854) (s.indices 132780) s)
    (kw:rawMatrix s.memory (s.indices 184004) k k=K) (wspan:s.indices 184004+2*k*k≤s.indices 31):
    let r:=s.indices 184020
    let l:=s.indices 132853
    ∃ t f Q F S,execute smallCore t s=some f ∧ Halted smallCore f ∧ t≤smallCoreClock r l k ∧
      StoredFactorization (U*K*Vᴴ) r l Q F S f ∧ s.indices 31≤f.indices 31 ∧ (∀z,z<s.indices 31 → f.memory z=s.memory z):=by
  intro r l
  let Q:=rawMatrix s.memory (s.indices 184021) n r
  let S:=rawMatrix s.memory (s.indices 132854) n l
  let C:=rawMatrix s.memory (s.indices 184022) r k
  let D:=rawMatrix s.memory (s.indices 132780) l k
  let F:=C*K*Dᴴ
  have algebra:=compacted_pair_core s U V K right left
  obtain ⟨qspan,cspan,rle,_,qgram,qbounds,qn⟩:=right
  obtain ⟨sspan,dspan,lle,_,sgram,sbounds,sn⟩:=left
  obtain ⟨t,f,ex,hf,time,mat,fs,grows,mem,frame⟩:=build_small_core s pc (by rwa [width]) (by rwa [width]) (by rwa [width])
  rw [width] at time mat
  rw [kw] at mat
  have qr:f.indices 184021=s.indices 184021:=frame _ (by decide) (by decide)
  have sr:f.indices 132854=s.indices 132854:=frame _ (by decide) (by decide)
  have qs:s.indices 184021+2*n*r≤s.indices 31:=by simpa only [Nat.mul_assoc] using qspan
  have ss:s.indices 132854+2*n*l≤s.indices 31:=by simpa only [Nat.mul_assoc] using sspan
  refine ⟨t,f,Q,F,S,ex,hf,time,?_,grows,mem⟩
  refine ⟨frame _ (by decide) (by decide),frame _ (by decide) (by decide),?_,mat,?_,?_,fs,?_,
    rle.trans (min_le_left ..),lle.trans (min_le_left ..),algebra.1,qgram,sgram,fun i=>(qbounds i).1,fun i=>(sbounds i).1,qn,sn,algebra.2⟩
  · rw [qr];exact NLAFFTClientStoredCandidateMatrixPrefix.rawMatrix_prefix _ _ _ _ _ _ mem qs
  · rw [sr];exact NLAFFTClientStoredCandidateMatrixPrefix.rawMatrix_prefix _ _ _ _ _ _ mem ss
  · rw [qr];exact qs.trans grows
  · rw [sr];exact ss.trans grows
end NLARootBatch.FactoredPerturbation
end
