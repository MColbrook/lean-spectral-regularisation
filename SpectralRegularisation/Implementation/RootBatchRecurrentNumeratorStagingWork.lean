module

public import SpectralRegularisation.Implementation.RootBatchRefillNumeratorSideWork
public import SpectralRegularisation.Implementation.RootBatchReserveRecurrentNumeratorsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1550000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLANaturalIndexCode NLABalancedRecoveryStageSequence
  NLAFFTClientCauchyDenseCanonicalData NLAGeneralRectangularProductWords
def publishStagedArgs:List Assignment:=[.literal 3 0,.add 181212 187300 3,.add 181213 187301 3]
def refillNumerators:=sequenceProgram (refillSide false) (sequenceProgram (refillSide true) (program publishStagedArgs))
theorem stage_recurrent_numerators {n r l F:ℕ} (D:SourceData n r l) (a:MachineState) (pc:a.pc=0) (buf:OldNumeratorBuffer n a)
    (raw:NumeratorInputs D F a) (rnk:r≤n) (lnk:l≤n)
    (rightNew:a.indices 187303≤a.indices 181212) (leftNew:a.indices 187303≤a.indices 181213):
    ∃ t f,execute refillNumerators t a=some f ∧ Halted refillNumerators f ∧ t≤12*n*(r+l)+47 ∧
      NumeratorInputs D (a.indices 187303) f ∧ f.indices 31=a.indices 31 ∧
      (∀ x,x<a.indices 187300 ∨ a.indices 187303≤x → f.memory x=a.memory x) ∧
      (∀ k,33504≤k → k≠181212 → k≠181213 → f.indices k=a.indices k) ∧ ∀ k,9≤k → f.registers k=a.registers k:=by
  have rightEnd:a.indices 187300+2*(n*r)≤a.indices 187301:=by rw [buf.split];gcongr
  have leftEnd:a.indices 187301+2*(n*l)≤a.indices 187303:=by rw [buf.cutoff];gcongr
  have middle:a.indices 187301≤a.indices 187303:=by rw [buf.cutoff];omega
  have first:=refill_numerator_side false a pc
  change a.indices 187300+2*(a.indices 187302*a.indices 181210)≤a.indices 181212 → _ at first
  obtain ⟨u,b,go,st,ucost,rwords,frame1,ix1,re1⟩:=first (by rw [buf.order,raw.right_rank];exact rightEnd.trans (middle.trans rightNew))
  let c:={b with pc:=0}
  have hi (k:ℕ) (hk:33504≤k):c.indices k=a.indices k:=ix1 k (by omega) (by simp only [List.mem_cons,List.not_mem_nil,or_false];omega)
  have second:=refill_numerator_side true c rfl
  change c.indices 187301+2*(c.indices 187302*c.indices 181211)≤c.indices 181213 → _ at second
  obtain ⟨v,d,move,sm,vcost,lwords,frame2,ix2,re2⟩:=second (by rw [hi _ (by decide),hi _ (by decide),hi _ (by decide),hi _ (by decide),buf.order,raw.left_rank];exact leftEnd.trans leftNew)
  let e:={d with pc:=0}
  have hj (k:ℕ) (hk:33504≤k):e.indices k=a.indices k:=(ix2 k (by omega) (by simp only [List.mem_cons,List.not_mem_nil,or_false];omega)).trans (hi k hk)
  obtain ⟨pub,hp,_⟩:=program_correct publishStagedArgs e rfl
  let f:=run publishStagedArgs e
  have fm:f.memory=d.memory:=run_memory _ _
  have cfg:f.indices 181212=a.indices 187300 ∧ f.indices 181213=a.indices 187301:=by
    simp [f,publishStagedArgs,run,applyAssignment,destination,value,hj _ (by decide : 33504≤187300),hj _ (by decide : 33504≤187301)]
  have idx (k:ℕ) (hk:33504≤k) (nr:k≠181212) (nl:k≠181213):f.indices k=a.indices k:=by
    simpa [f,publishStagedArgs,run,applyAssignment,destination,value,Function.update_of_ne nr,Function.update_of_ne nl,Function.update_of_ne (show k≠3 by omega)] using hj k hk
  have rrw (i:ℕ) (hit:i<n*r):NLAPolynomialDegree.readComplex b.memory (a.indices 187300) i=NLAPolynomialDegree.readComplex a.memory (a.indices 181212) i:=by
    exact rwords i (by simpa [oldWidth,buf.order,raw.right_rank] using hit)
  have llw (i:ℕ) (hit:i<n*l):NLAPolynomialDegree.readComplex d.memory (a.indices 187301) i=NLAPolynomialDegree.readComplex c.memory (a.indices 181213) i:=by
    have v:=lwords i (by simpa [oldWidth,hi 187302 (by decide),hi 181211 (by decide),buf.order,raw.left_rank] using hit)
    simpa only [stagedInput,freshInput,ite_true,hi 187301 (by decide),hi 181213 (by decide)] using v
  have m1 (x:ℕ) (hx:x<a.indices 187300 ∨ a.indices 187300+2*(n*r)≤x):b.memory x=a.memory x:=frame1 x (by simpa [stagedInput,oldWidth,buf.order,raw.right_rank] using hx)
  have m2 (x:ℕ) (hx:x<a.indices 187301 ∨ a.indices 187301+2*(n*l)≤x):d.memory x=c.memory x:=frame2 x (by simpa [stagedInput,oldWidth,hi 187301 (by decide),hi 187302 (by decide),hi 181211 (by decide),buf.order,raw.left_rank] using hx)
  have staged:NumeratorInputs D (a.indices 187303) f:=by
    refine ⟨(idx _ (by decide) (by decide) (by decide)).trans raw.right_rank,(idx _ (by decide) (by decide) (by decide)).trans raw.left_rank,?_,?_,?_,?_⟩
    · rw [cfg.1,Nat.mul_assoc];exact rightEnd.trans middle
    · rw [cfg.2,Nat.mul_assoc];exact leftEnd
    · ext i j;rw [cfg.1,fm,←raw.q];change NLAPolynomialDegree.readComplex d.memory (a.indices 187300) (i.val*r+j.val)=_
      have ir:=NLALocalIterationCauchyMatrixLayout.entry_lt r n i.val j.val i.isLt j.isLt
      have tight:i.val*r+j.val<n*r:=by simpa only [Nat.mul_comm r n] using ir
      apply Eq.trans _ (rrw _ tight);apply read_prefix _ _ (a.indices 187301) _ _ (fun x hx=>m2 x (Or.inl hx));omega
    · ext i j;rw [cfg.2,fm,←raw.left];change NLAPolynomialDegree.readComplex d.memory (a.indices 187301) (i.val*l+j.val)=_
      have ir:=NLALocalIterationCauchyMatrixLayout.entry_lt l n i.val j.val i.isLt j.isLt
      apply (llw _ (by simpa [Nat.mul_comm] using ir)).trans
      apply Complex.ext <;> apply m1 _ (Or.inr (by omega))
  have rt:=execute_sequence _ _ _ _ _ _ _ move sm pub
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go st rt,halted_sequence _ _ _ (halted_sequence _ _ _ hp),?_,⟨staged.right_rank,staged.left_rank,staged.right_span,staged.left_span,staged.q,staged.left⟩,?_,?_,idx,?_⟩
  · change u+1+(v+1+3)≤_
    change u≤12*(a.indices 187302*a.indices 181210)+21 at ucost
    change v≤12*(c.indices 187302*c.indices 181211)+21 at vcost
    rw [buf.order,raw.right_rank] at ucost
    rw [hi 187302 (by decide),hi 181211 (by decide),buf.order,raw.left_rank] at vcost
    nlinarith only [ucost,vcost]
  · change f.indices 31=a.indices 31
    simp [f,publishStagedArgs,run,applyAssignment,destination,value,e,(ix2 31 (by decide) (by decide)).trans (ix1 31 (by decide) (by decide))]
  · intro x hx;change f.memory x=a.memory x;rw [fm];apply (m2 x (by rcases hx with h|h <;> omega)).trans (m1 x (by rcases hx with h|h <;> omega))
  · intro k hk;exact (congrFun (run_reals publishStagedArgs e) k).trans ((re2 k hk).trans (re1 k hk))
end NLARootBatch.ReferenceTransport
end
