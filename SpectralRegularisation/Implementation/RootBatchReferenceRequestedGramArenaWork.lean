module

public import SpectralRegularisation.Implementation.RootAssemblyMomentGramCacheRequestedWork
public import SpectralRegularisation.Implementation.RootBatchReferenceBuildLowGramArenaWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentGramCacheLowBuildWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentGramCacheBitsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
namespace NLARootBatch.MomentConstruction
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence

theorem requested_tail_gram_with_arena (left:Bool) (s:MachineState) (pc:s.pc=0) (n d p:ℕ) (R:ℕ→ℕ→ℂ)
    (n2:2≤n) (hd:d≤n) (dim:s.indices 180000=n) (count:s.indices 185150=d) (prec:s.indices 186203=p)
    (live:s.indices (gramRBank left)+2*(n*n)≤s.indices 31)
    (input:∀ i<n,∀ j<n,NLAPolynomialDegree.readComplex s.memory (s.indices (gramRBank left)) (j*n+i)=R i j)
    (bound:∀ i<n,∀ j<n,‖R i j‖≤4):
    let m:=tailOrder (n-d)
    ∃ t f,execute (requestedGram left) t s=some f ∧ Halted (requestedGram left) f ∧
      t≤3*Nat.clog 2 (2*n)+15+4200*n*n*(momentPackingBits n p+1) ∧ f.indices 31≤s.indices 31+26*(n+1)^2 ∧ s.indices 31≤f.indices 186215 ∧
      f.indices 186215+2*(m*m)≤f.indices 31 ∧
      (∀ i j:Fin (n-d),‖NLAPolynomialDegree.readComplex f.memory (f.indices 186215) (j.val*m+i.val)-
        ((tailMatrix d n R)ᴴ*(tailMatrix d n R)) i j‖≤((2:ℝ)^p)⁻¹) ∧
      f.indices 180000=n ∧ f.indices (gramRBank left)=s.indices (gramRBank left) ∧
      (∀ x,x<s.indices 31 → f.memory x=s.memory x) ∧
      (∀ i:ℕ, 186000 ≤ i → i < 186128 → f.indices i=s.indices i ∧ f.registers i=s.registers i):=by
  intro m
  obtain ⟨a,args,ha,bits,top,mem,re,ix⟩:=gram_bits_from_words s pc n p dim prec
  let c:MachineState:={a with pc:=0}
  have ptr:c.indices (gramRBank left)=s.indices (gramRBank left):=by cases left <;> exact ix _ (by decide) (by decide) (by decide)
  have read(i:ℕ)(hi:i<n)(j:ℕ)(hj:j<n):NLAPolynomialDegree.readComplex c.memory (c.indices (gramRBank left)) (j*n+i)=R i j:=by
    change NLAPolynomialDegree.readComplex a.memory (c.indices (gramRBank left)) (j*n+i)=_;rw [ptr,mem];exact input i hi j hj
  obtain ⟨v,g,build,hg,cost,area,oldTop,span,values,N,Rptr,low,safe⟩:=build_low_gram_with_arena left c rfl n d p R n2 hd
    ((ix _ (by decide) (by decide) (by decide)).trans dim) ((ix _ (by decide) (by decide) (by decide)).trans count) bits
    (by change c.indices (gramRBank left)+_≤a.indices 31;rw [ptr,top];exact live) read bound
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ args ha build,halted_sequence _ _ _ hg,?_,?_,?_,span,values,N,Rptr.trans ptr,?_,?_⟩
  · change 3*Nat.clog 2 (2*n)+14+1+v≤_;omega
  · change g.indices 31≤s.indices 31+_;simpa only [c, top] using area
  · exact top.symm.le.trans oldTop
  · intro x hx;exact (low x (top ▸ hx)).trans (congrFun mem x)
  · intro i lo hi;exact ⟨(safe i lo hi).1.trans (ix i (by omega) (by omega) (by omega)),(safe i lo hi).2.trans (congrFun re i)⟩
end NLARootBatch.MomentConstruction
end
