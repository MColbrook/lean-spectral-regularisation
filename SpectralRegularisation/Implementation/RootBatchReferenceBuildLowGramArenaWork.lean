module

public import SpectralRegularisation.Implementation.RootAssemblyMomentGramCacheLowBuildWork
public import SpectralRegularisation.Implementation.RootBatchReferenceBuildGramArenaWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentGramCacheBuildWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentGramCacheExtractTailWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentGramCacheTailPrecisionWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentGramCacheStagingFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
namespace NLARootBatch.MomentConstruction
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.Packed
theorem build_low_gram_with_arena (left:Bool) (s:MachineState) (pc:s.pc=0) (n d p:ℕ) (R:ℕ→ℕ→ℂ)
    (n2:2≤n) (hd:d≤n) (dim:s.indices 180000=n) (count:s.indices 185150=d)
    (bits:s.indices 186202=momentPackingBits n p)
    (live:s.indices (gramRBank left)+2*(n*n)≤s.indices 31)
    (input:∀ i<n,∀ j<n,NLAPolynomialDegree.readComplex s.memory (s.indices (gramRBank left)) (j*n+i)=R i j)
    (bound:∀ i<n,∀ j<n,‖R i j‖≤4):
    let m:=tailOrder (n-d)
    ∃ t f,execute (buildLowGram left) t s=some f ∧ Halted (buildLowGram left) f ∧
      t≤4200*n*n*(momentPackingBits n p+1) ∧ f.indices 31≤s.indices 31+26*(n+1)^2 ∧ s.indices 31≤f.indices 186215 ∧
      f.indices 186215+2*(m*m)≤f.indices 31 ∧
      (∀ i j:Fin (n-d),‖NLAPolynomialDegree.readComplex f.memory (f.indices 186215) (j.val*m+i.val)-
        ((tailMatrix d n R)ᴴ*(tailMatrix d n R)) i j‖≤((2:ℝ)^p)⁻¹) ∧
      f.indices 180000=n ∧ f.indices (gramRBank left)=s.indices (gramRBank left) ∧
      (∀ x,x<s.indices 31 → f.memory x=s.memory x) ∧
      (∀ i:ℕ, 186000 ≤ i → i < 186128 → f.indices i=s.indices i ∧ f.registers i=s.registers i):=by
  intro m
  let q:=n-d
  let b:=momentPackingBits n p
  obtain ⟨u,a,extract,ha,prep,N,ptr,total,savedN,savedR,entries,old,keepBits,features⟩:=
    extract_gram_tail left s pc n d R n2 hd dim count live input
  let c:MachineState:={a with pc:=0}
  obtain ⟨m2,mn,b1,budget,accuracy⟩:=embedded_tail_precision (d:=d) n2 p
  have mag(i:ℕ)(hi:i<m)(j:ℕ)(hj:j<m):‖paddedTail q d R i j‖≤4:=by
    by_cases h:i<q ∧ j<q
    · rw [paddedTail,if_pos h];exact bound _ (by dsimp [q] at h;omega) _ (by dsimp [q] at h;omega)
    · rw [paddedTail,if_neg h,norm_zero];norm_num
  obtain ⟨v,g,build,hg,cost,foot,fresh,span,vals,low,save⟩:=
    build_gram_with_arena left c rfl m b (paddedTail q d R) m2 b1 budget N (keepBits.trans bits) total.le entries mag
  have high:∀ i:ℕ, 186216 ≤ i → g.indices i=c.indices i:=(gram_cache_staging_frame left build).1
  let h:MachineState:={g with pc:=0}
  obtain ⟨write,hw,_⟩:=program_correct (restoreGramBasis left) h rfl
  let y:=run (restoreGramBasis left) h
  have nword:h.indices 186224=n:=(high _ (by decide)).trans savedN
  have rword:h.indices 186225=s.indices (gramRBank left):=(high _ (by decide)).trans savedR
  have published:y.indices 180000=n ∧ y.indices (gramRBank left)=s.indices (gramRBank left):=by
    cases left <;> simp [y,run,restoreGramBasis,gramRBank,applyAssignment,destination,value,nword,rword,gramRBank] at *
  have yi(i:ℕ)(out:i∉(restoreGramBasis left).map destination):y.indices i=g.indices i:=by
    apply run_index_outside;intro z hz eq;exact out (List.mem_map.mpr ⟨z,hz,eq.symm⟩)
  have ym:y.memory=g.memory:=run_memory (restoreGramBasis left) h
  have yr:y.registers=g.registers:=run_reals (restoreGramBasis left) h
  have top:a.indices 31=s.indices 31+2*n+2*(m*m):=by rw [←total,ptr]
  have base:y.indices 186215=g.indices 186215:=yi _ (by cases left <;> decide)
  have fin:y.indices 31=g.indices 31:=yi _ (by cases left <;> decide)
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ extract ha (execute_sequence _ _ _ _ _ _ _ build hg write),
    halted_sequence _ _ _ (halted_sequence _ _ _ hw),?_,?_,?_,?_,?_,published.1,published.2,?_,?_⟩
  · change u+1+(v+1+3)≤4200*n*n*(b+1)
    change v≤4000*(m*m)*(b+1) at cost
    have mx:=Nat.mul_le_mul_right (b+1) (Nat.mul_le_mul mn mn);change m*m*(b+1)≤n*n*(b+1) at mx
    nlinarith [Nat.mul_le_mul n2 n2]
  · change y.indices 31≤_
    change g.indices 31=a.indices 31+18*(m*m)+4*m at foot
    rw [fin,foot,top]
    have sq:=Nat.mul_le_mul mn mn
    nlinarith only [mn,sq,Nat.zero_le n]
  · change s.indices 31≤y.indices 186215;rw [base];change a.indices 31≤g.indices 186215 at fresh;omega
  · change y.indices 186215+2*(m*m)≤y.indices 31;rw [base,fin];exact span
  · intro i j
    have iq:i.val<q:=i.isLt
    have jq:j.val<q:=j.isLt
    have qm:q≤m:=by dsimp [m,q,tailOrder];omega
    have err:=vals j.val (jq.trans_le qm) i.val (iq.trans_le qm)
    rw [padded_gram_value R iq jq] at err
    have eq:=gram_entry_eq_inner (tailMatrix d n R) (trailingEntries d R) (fun _ _=>rfl) i j
    change ‖NLAPolynomialDegree.readComplex y.memory (y.indices 186215) (j.val*m+i.val)-_‖≤_
    rw [ym,base,←eq];exact err.trans accuracy
  · intro x hx
    exact (congrFun ym x).trans ((low x (by change x<a.indices 31;omega)).trans (old x hx))
  · intro i lo hi
    exact ⟨(yi i (by cases left <;> simp [restoreGramBasis,gramRBank,destination] <;> omega)).trans ((save i lo hi).1.trans (features i lo hi).1),
      (congrFun yr i).trans ((save i lo hi).2.trans (features i lo hi).2)⟩
end NLARootBatch.MomentConstruction
end
