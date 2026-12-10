module

public import SpectralRegularisation.Implementation.OrdinaryPaddedCoefficientRowWork
public import SpectralRegularisation.Implementation.RootBatchLeaseExactHeadPairWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace NLARootBatch.MomentEmbed
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLAPolynomialDegree
def padRowArgs : List Assignment:=[.literal 6 0,.literal 7 1,.literal 8 2,.add 0 187500 6,.add 1 187503 6,.add 16 187501 6,
 .add 17 187502 8,.add 187505 187502 7]
def putPrefix:Program:=[.literal 5 0 1,.write 187502 187504 2,.write 187505 5 3,.halt]
def widenOneRow:=sequenceProgram (program padRowArgs) (sequenceProgram NLAPolynomialPadCopy.padCopyProgram putPrefix)
theorem put_prefix (a:MachineState) (pc:a.pc=0) (next:a.indices 187505=a.indices 187502+1):
    ∃ f,execute putPrefix 3 a=some f ∧ Halted putPrefix f ∧ f.indices=a.indices ∧
      NLAPolynomialDegree.readComplex f.memory (a.indices 187502) 0=((a.registers 187504:ℝ):ℂ) ∧
      (∀ x,x<a.indices 187502 ∨ a.indices 187502+2≤x → f.memory x=a.memory x) ∧ ∀ k,5<k → f.registers k=a.registers k:=by
  let m:=Function.update (Function.update a.memory (a.indices 187502) (a.registers 187504)) (a.indices 187505) 0
  let f:MachineState:={a with pc:=3,memory:=m,registers:=Function.update a.registers 5 0}
  refine ⟨f,?_,by rfl,rfl,?_,?_,?_⟩
  · simp [putPrefix,execute,step,pc,f,m]
  · apply Complex.ext <;> simp [NLAPolynomialDegree.readComplex,f,m,next]
  · intro x hx;simp [f,m,Function.update_of_ne (show x≠a.indices 187505 by omega),Function.update_of_ne (show x≠a.indices 187502 by omega)]
  · intro k hk;simp [f,Function.update_of_ne (show k≠5 by omega)]
theorem widen_one_row (a:MachineState) (pc:a.pc=0) (m count src dest:ℕ)
    (size:a.indices 187500=m) (copy:a.indices 187503=count) (sourceAt:a.indices 187501=src) (destAt:a.indices 187502=dest)
    (fit:count≤m) (disj:count=0 ∨ src+2*count≤dest):
    ∃ t f,execute widenOneRow t a=some f ∧ Halted widenOneRow f ∧ t≤19*m+40 ∧
      NLAPolynomialDegree.readComplex f.memory dest 0=((a.registers 187504:ℝ):ℂ) ∧
      (∀ i,i<m → NLAPolynomialDegree.readComplex f.memory dest (i+1)=if i<count then NLAPolynomialDegree.readComplex a.memory src i else 0) ∧
      (∀ x,x<dest ∨ dest+2*(m+1)≤x → f.memory x=a.memory x) ∧
      (∀ k,34≤k → k≠187505 → f.indices k=a.indices k) ∧ ∀ k,5<k → f.registers k=a.registers k:=by
  let b:=run padRowArgs a
  let c:={b with pc:=0}
  obtain ⟨pre,hb,_⟩:=program_correct padRowArgs a pc
  have cfg:c.indices 0=m ∧ c.indices 1=count ∧ c.indices 16=src ∧ c.indices 17=dest+2 ∧ c.indices 187502=dest ∧ c.indices 187505=dest+1:=by
    simp [b,c,padRowArgs,run,applyAssignment,value,destination,size,copy,sourceAt,destAt]
  obtain ⟨v,g,go,hg,word,mem,idx,rg,price⟩:=NLAOrdinaryPaddedCoefficientRow.rowProgram_correct m count src (dest+2) fit
    (by rcases disj with h|h;exact Or.inl h;exact Or.inr (Or.inr (by omega))) c rfl cfg.1 cfg.2.1 cfg.2.2.1 cfg.2.2.2.1
  have gd:g.indices 187502=dest:=(idx _ (by decide)).trans cfg.2.2.2.2.1
  have gn:g.indices 187505=dest+1:=(idx _ (by decide)).trans cfg.2.2.2.2.2
  let h:={g with pc:=0}
  obtain ⟨f,last,hf,fi,head,other,re⟩:=put_prefix h rfl (show g.indices 187505=g.indices 187502+1 by omega)
  have cm:c.memory=a.memory:=run_memory _ _
  have cr:c.registers=a.registers:=run_reals _ _
  change NLAPolynomialDegree.readComplex f.memory (g.indices 187502) 0=((g.registers 187504:ℝ):ℂ) at head
  rw [gd,rg _ (by decide),cr] at head
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ pre hb (execute_sequence _ _ _ _ _ _ _ go hg last),halted_sequence _ _ _ (halted_sequence _ _ _ hf),?_,head,?_,?_,?_,?_⟩
  · change 8+1+(v+1+3)≤_;omega
  · intro i hi;have ptr:dest+2+2*i=dest+2*(i+1):=by omega
    have rr:f.memory (dest+2+2*i)=g.memory (dest+2+2*i):=other _ (Or.inr (by change g.indices 187502+2≤_; rw [gd];omega))
    have ii:f.memory (dest+2+2*i+1)=g.memory (dest+2+2*i+1):=other _ (Or.inr (by change g.indices 187502+2≤_;rw [gd];omega))
    have eq:NLAPolynomialDegree.readComplex f.memory dest (i+1)=NLAPolynomialDegree.readComplex g.memory (dest+2) i:=by
      unfold NLAPolynomialDegree.readComplex
      rw [←ptr,rr,ii]
    change NLAPolynomialDegree.readComplex f.memory dest (i+1)=_
    rw [eq,word i hi,cm]
  · intro x hx;apply (other x (by change x<g.indices 187502 ∨ g.indices 187502+2≤x;rw [gd];omega)).trans
    exact (mem _ (by omega)).trans (congrFun cm x)
  · intro k hk skip;apply (congrFun fi k).trans;apply (idx k hk).trans;change (run padRowArgs a).indices k=a.indices k;apply run_index_outside;intro w hw eq
    have no:k∉padRowArgs.map destination:=by simp [padRowArgs,destination];omega
    exact no (List.mem_map.mpr ⟨w,hw,eq.symm⟩)
  · intro k hk;exact (re k hk).trans ((rg k (by omega)).trans (congrFun cr k))
end NLARootBatch.MomentEmbed
end
