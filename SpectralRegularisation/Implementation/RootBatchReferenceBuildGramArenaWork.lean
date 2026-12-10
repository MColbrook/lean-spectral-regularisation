module

public import SpectralRegularisation.Implementation.RootAssemblyMomentGramCacheBuildWork
public import SpectralRegularisation.Implementation.RootBatchReferencePrepareGramArenaWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentGramCacheProgramWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentGramCacheLoopWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentGramCacheGatherWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 18000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLARootBatch.Packed NLANodewiseQuotient NLARootMixedQR
theorem build_gram_with_arena (left:Bool) (s:MachineState) (pc:s.pc=0) (n b:ℕ)
    (R:ℕ→ℕ→ℂ) (n2:2≤n) (hb:1≤b) (budget:(2*n)^4≤2^b)
    (dim:s.indices 180000=n) (bits:s.indices 186202=b)
    (live:s.indices (gramRBank left)+2*(n*n)≤s.indices 31)
    (input:∀ i<n,∀ j<n,NLAPolynomialDegree.readComplex s.memory (s.indices (gramRBank left)) (j*n+i)=R i j)
    (bound:∀ i<n,∀ j<n,‖R i j‖≤4):
    ∃ t f,execute (gramCacheProgram left) t s=some f ∧ Halted (gramCacheProgram left) f ∧
      t≤4000*(n*n)*(b+1) ∧ f.indices 31=s.indices 31+18*(n*n)+4*n ∧ s.indices 31≤f.indices 186215 ∧ f.indices 186215+2*(n*n)≤f.indices 31 ∧
      (∀ j<n,∀ i<n,‖NLAPolynomialDegree.readComplex f.memory (f.indices 186215) (j*n+i)-gramEntry R n i j‖≤16*rowTolerance n b) ∧
      (∀ x,x<s.indices 31 → f.memory x=s.memory x) ∧
      (∀ i : ℕ, 186000 ≤ i → i < 186128 → f.indices i=s.indices i ∧ f.registers i=s.registers i):=by
  obtain ⟨u,a,prep,ha,preCost,res,grow,prepEnd,N,P,old,keep,_⟩:=
    prepare_gram_with_arena left s pc n b R n2 hb budget dim bits live input bound
  let c:MachineState:={a with pc:=0}
  let cache:=a.indices 31
  let scratch:=cache+2*(n*n)
  let ptr:=s.indices (gramRBank left)
  have resC:GramResident n b cache R c:=res.move le_rfl (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl)
  obtain ⟨g,start,hg,init⟩:=reserve_gram_cache c rfl resC N P
  let d:MachineState:={g with pc:=0}
  have initial:GramTrail n b cache scratch ptr 0 R c d:=init.pc 0
  have read(i:ℕ)(hi:i<n)(j:ℕ)(hj:j<n):NLAPolynomialDegree.readComplex c.memory ptr (j*n+i)=R i j:=by
    have before:=Nat.mul_le_mul_right n hj;rw [Nat.succ_mul] at before
    exact (gram_word_frame old (x:=ptr+2*(j*n+i)) (by dsimp [ptr];omega)).trans (input i hi j hj)
  obtain ⟨v,h,loop,hh,trail,loopCost⟩:=run_gram_cache_columns c d rfl initial (live.trans grow) read bound
  let e:MachineState:={h with pc:=0}
  have sep:cache+2*(n*n)≤scratch:=le_rfl
  obtain ⟨w,f,gather,hf,copyCost,entries,mem,top,high,hr⟩:=
    gather_gram_columns e rfl n b cache scratch R trail.nword trail.scratchWord trail.dense sep
      (le_of_eq trail.frontier.symm) trail.previous
  have base:f.indices 186215=cache:=(high _ (by decide) (by decide)).trans trail.dense
  have endp:f.indices 31=scratch+10*n*n:=top.trans trail.frontier
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ prep ha (execute_sequence _ _ _ _ _ _ _ start hg
    (execute_sequence _ _ _ _ _ _ _ loop hh gather)),
    halted_sequence _ _ _ (halted_sequence _ _ _ (halted_sequence _ _ _ hf)),?_,?_,?_,?_,?_,?_,?_⟩
  · change u+1+(9+1+(v+1+w))≤_
    unfold gramColumnPrice at loopCost
    have hsq:n≤n*n:=by nlinarith
    have cube:n*n≤n*n*b:=by simpa using Nat.mul_le_mul_left (n*n) hb
    nlinarith
  · change f.indices 31=s.indices 31+18*(n*n)+4*n
    rw [endp];dsimp only [scratch,cache];rw [prepEnd];ring
  · change s.indices 31≤f.indices 186215;rw [base];exact grow
  · change f.indices 186215+2*(n*n)≤f.indices 31;rw [base,endp];omega
  · change ∀ j<n,∀ i<n,‖NLAPolynomialDegree.readComplex f.memory (f.indices 186215) (j*n+i)-gramEntry R n i j‖≤_
    rw [base];exact entries
  · intro x hx
    have range:x<cache:=hx.trans_le grow
    exact (mem x range).trans ((trail.prefixMemory x range).trans (old x hx))
  · intro i lo hi
    exact ⟨(high i (by omega) (by simp;omega)).trans ((trail.saved i lo hi).1.trans (keep i lo hi).1),
      (hr i (by omega)).trans ((trail.saved i lo hi).2.trans (keep i lo hi).2)⟩
end NLARootBatch.MomentConstruction
end
