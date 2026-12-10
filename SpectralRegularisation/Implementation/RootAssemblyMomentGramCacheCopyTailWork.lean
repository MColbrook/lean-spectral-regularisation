module

public import SpectralRegularisation.Implementation.RootAssemblyMomentGramCacheLowIdentityWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentGramCacheLoopWork
public import SpectralRegularisation.Implementation.RootBatchPencilRecordBankWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLAStridedRowCopyProgram
  NLAStridedRowCopyExecution NLANodewiseQuotient

def copyTailArgs:List Assignment:=[.literal 186229 0,.add 0 186220 186229,.add 1 186220 186229,
  .add 2 186224 186229,.add 3 186220 186229,.add 15 186227 186229,.add 16 186223 186229]
def copyGramTail:=sequenceProgram (program copyTailArgs) rowCopyProgram

/-- The copied block has row and column labels d+i,d+j in the original factor. When fewer than two labels remain the unused padding stays physically zero. -/
theorem copy_gram_tail (s:MachineState) (pc:s.pc=0) (n d ptr dest:ℕ) (R:ℕ→ℕ→ℂ) (hd:d≤n)
    (Q:s.indices 186220=n-d) (N:s.indices 186224=n) (T:s.indices 186223=dest)
    (X:s.indices 186227=ptr+2*(d*n+d)) (apart:ptr+2*(n*n)+2*n≤dest)
    (inR:∀ i<n,∀ j<n,NLAPolynomialDegree.readComplex s.memory ptr (j*n+i)=R i j)
    (zeros:∀ x<2*(tailOrder (n-d)*tailOrder (n-d)),s.memory (dest+x)=0):
    ∃ t f,execute copyGramTail t s=some f ∧ Halted copyGramTail f ∧ t≤(n-d)*(12*(n-d)+16)+33 ∧
      (∀ i<tailOrder (n-d),∀ j<tailOrder (n-d),NLAPolynomialDegree.readComplex f.memory dest (j*tailOrder (n-d)+i)=paddedTail (n-d) d R i j) ∧
      (∀ x,x<dest → f.memory x=s.memory x) ∧ f.indices 31=s.indices 31 ∧
      (∀ i : ℕ, 178000 ≤ i → i≠186229 → f.indices i=s.indices i) ∧
      (∀ i : ℕ, 178000 ≤ i → f.registers i=s.registers i):=by
  let q:=n-d
  let m:=tailOrder q
  let a:=run copyTailArgs s
  let c:MachineState:={a with pc:=0}
  have cfg:c.indices 0=q ∧ c.indices 1=q ∧ c.indices 2=n ∧ c.indices 3=q ∧
      c.indices 15=ptr+2*(d*n+d) ∧ c.indices 16=dest:=by
    simp [q,c,a,copyTailArgs,run,applyAssignment,destination,value,Q,N,T,X]
  obtain ⟨rows,cols,ss,ds,fromP,toP⟩:=cfg
  have sum:d+q=n:=by dsimp [q];omega
  have gap:ptr+2*(d*n+d)+q*(2*n)≤dest:=by nlinarith [congrArg (fun v=>v*n) sum]
  obtain ⟨u,g,cp,hg,_,cost,copied,_,_,_,_,mem,ix,reg⟩:=
    rowCopyProgram_correct q q n q (ptr+2*(d*n+d)) dest c rfl rows cols ss ds fromP toP
      (by omega) le_rfl (Or.inl gap)
  have old:c.memory=s.memory:=run_memory copyTailArgs s
  obtain ⟨go,hh,_⟩:=program_correct copyTailArgs s pc
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hh cp,halted_sequence _ _ _ hg,?_,?_,
    fun x hx=>(mem x (Or.inl hx)).trans (congrFun old x),?_,?_,?_⟩
  · change 7+1+u≤q*(12*q+16)+33;omega
  · intro i hi j hj
    change i<m at hi
    change j<m at hj
    change NLAPolynomialDegree.readComplex g.memory dest (j*m+i)=paddedTail q d R i j
    by_cases inside:i<q ∧ j<q
    · have e:=NLARootBatch.Log.copied_complex copied (⟨j,inside.2⟩:Fin q) (⟨i,inside.1⟩:Fin q)
      change NLAPolynomialDegree.readComplex g.memory dest (j*q+i)=
        NLAPolynomialDegree.readComplex c.memory (ptr+2*(d*n+d)) (j*n+i) at e
      rw [show j*m+i=j*q+i from padded_inside inside.1 inside.2,e,old]
      rw [paddedTail,if_pos inside]
      convert inR (d+i) (by omega) (d+j) (by omega) using 1
      change complexWord s.memory (ptr+2*(d*n+d)+2*(j*n+i))=complexWord s.memory (ptr+2*((d+j)*n+(d+i)))
      congr 1 <;> ring
    · rw [paddedTail,if_neg inside]
      have outside:q*q≤j*m+i:=padded_outside hi hj inside
      have upper:=Nat.mul_le_mul_right m hj;rw [Nat.succ_mul] at upper
      have span:j*m+i<m*m:=by omega
      have zero(k:ℕ)(hk:k<2):g.memory (dest+2*(j*m+i)+k)=0:=by
        have frame:=mem (dest+2*(j*m+i)+k) (Or.inr (by nlinarith))
        rw [old] at frame;rw [frame]
        simpa only [Nat.add_assoc] using zeros (2*(j*m+i)+k) (by change _<2*(m*m);omega)
      apply Complex.ext
      · change g.memory (dest+2*(j*m+i))=0
        simpa using zero 0 (by decide)
      · exact zero 1 (by decide)
  · have top:=execute_keeps_index _ _ _ _ _ (by unfold programKeepsIndex;decide +kernel : programKeepsIndex rowCopyProgram 31) cp
    exact top.trans (by simp [c,a,copyTailArgs,run,applyAssignment,destination,value])
  · intro i high outside
    apply (ix i (by omega)).trans
    change (run copyTailArgs s).indices i=s.indices i
    apply run_index_outside;intro z hz eq
    have out:i∉copyTailArgs.map destination:=by simp [copyTailArgs,destination];omega
    exact out (List.mem_map.mpr ⟨z,hz,eq.symm⟩)
  · intro i high;exact (reg i (by omega)).trans (congrFun (run_reals copyTailArgs s) i)
end NLARootBatch.MomentConstruction
end
