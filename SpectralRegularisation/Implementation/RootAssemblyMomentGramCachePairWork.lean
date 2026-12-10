module

public import SpectralRegularisation.Implementation.RootAssemblyMomentGramCacheRetainWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 28000
namespace NLARootBatch.MomentConstruction
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
def bothRetainedGrams:=sequenceProgram (retainedGram false) (retainedGram true)
theorem gram_read_before {a b:MachineState} {ptr j:ℕ} (mem:∀ x,x<a.indices 31 →b.memory x=a.memory x)
    (endWord:ptr+2*j+1<a.indices 31):NLAPolynomialDegree.readComplex b.memory ptr j=NLAPolynomialDegree.readComplex a.memory ptr j:=by
  unfold NLAPolynomialDegree.readComplex
  rw [mem _ (by omega),mem _ endWord]

theorem both_measured_grams (s:MachineState) (pc:s.pc=0) (n d p:ℕ) (R:Bool→ℕ→ℕ→ℂ)
    (n2:2≤n) (hd:d≤n) (dim:s.indices 180000=n) (count:s.indices 185150=d) (prec:s.indices 186203=p)
    (live:∀ side,s.indices (gramRBank side)+2*(n*n)≤s.indices 31)
    (input:∀ side,∀ i<n,∀ j<n,NLAPolynomialDegree.readComplex s.memory (s.indices (gramRBank side)) (j*n+i)=R side i j)
    (bound:∀ side,∀ i<n,∀ j<n,‖R side i j‖≤4):
    ∃t f,execute bothRetainedGrams t s=some f ∧ Halted bothRetainedGrams f ∧
      t≤2*(3*Nat.clog 2 (2*n)+18+4200*n*n*(momentPackingBits n p+1))+1 ∧
      (∀ side,s.indices 31≤f.indices (gramResultPort side) ∧ MeasuredTailGram n d p (R side) (f.indices (gramResultPort side)) f) ∧
      f.indices 180000=n ∧ f.indices 185150=d ∧ f.indices 186203=p ∧
      (∀ x,x<s.indices 31 → f.memory x=s.memory x) ∧
      (∀ i:ℕ, 186000 ≤ i → i < 186128 → f.indices i=s.indices i ∧ f.registers i=s.registers i):=by
  obtain ⟨u,a,first,ha,c1,ar,right,N,other,cut,P,_,memory,safe⟩:=retain_measured_gram false s pc n d p (R false) n2 hd dim count prec (live false) (input false) (bound false)
  let c:MachineState:={a with pc:=0}
  change a.indices (gramRBank true)=s.indices (gramRBank true) at other
  have grow:s.indices 31≤a.indices 31:=by have:=right.span;omega
  have bank:c.indices (gramRBank true)=s.indices (gramRBank true):=other
  have read(i:ℕ)(hi:i<n)(j:ℕ)(hj:j<n):NLAPolynomialDegree.readComplex c.memory (c.indices (gramRBank true)) (j*n+i)=R true i j:=by
    rw [bank];apply Eq.trans _ (input true i hi j hj);apply gram_read_before (a:=s) (b:=c) memory
    have cap:=live true;have up:=Nat.mul_le_mul_right n hj;rw [Nat.succ_mul] at up;omega
  obtain ⟨v,g,second,hg,c2,bl,left,GN,_,GC,GP,saved,frame,last⟩:=retain_measured_gram true c rfl n d p (R true) n2 hd N cut P (by rw [bank];exact (live true).trans grow) read (bound true)
  change g.indices (gramResultPort false)=a.indices (gramResultPort false) at saved
  change a.indices 31≤g.indices (gramResultPort true) at bl
  have grow2:a.indices 31≤g.indices 31:=by have:=left.span;omega
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ first ha second,halted_sequence _ _ _ hg,by omega,?_,GN,GC,GP,?_,?_⟩
  · intro side;cases side
    · change s.indices 31≤g.indices (gramResultPort false) ∧ MeasuredTailGram n d p (R false) (g.indices (gramResultPort false)) _
      rw [saved];refine ⟨ar,⟨right.span.trans grow2,?_⟩⟩
      intro i j
      change ‖NLAPolynomialDegree.readComplex g.memory (a.indices (gramResultPort false)) _-_‖≤_
      rw [gram_read_before (a:=c) (b:=g) frame];exact right.entries i j
      let m:=tailOrder (n-d)
      have q:n-d≤m:=by dsimp [m,tailOrder];omega
      have upto:=Nat.mul_le_mul_right m (j.isLt.trans_le q);rw [Nat.succ_mul] at upto
      have ii:=i.isLt.trans_le q
      have cap:=right.span;change a.indices (gramResultPort false)+2*(m*m)≤a.indices 31 at cap
      change a.indices (gramResultPort false)+2*(j.val*m+i.val)+1<a.indices 31;omega
    · exact ⟨grow.trans bl,⟨left.span,left.entries⟩⟩
  · intro x hx;exact (frame _ (hx.trans_le grow)).trans (memory x hx)
  · intro i lo hi;exact ⟨(last i lo hi).1.trans (safe i lo hi).1,(last i lo hi).2.trans (safe i lo hi).2⟩
end NLARootBatch.MomentConstruction
end
