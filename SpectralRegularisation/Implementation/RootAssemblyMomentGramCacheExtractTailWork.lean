module

public import SpectralRegularisation.Implementation.RootAssemblyMomentGramCacheClearTailWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentGramCacheCopyTailWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence

def selectTailSquare (left:Bool):List Assignment:=[.literal 186229 0,.add 180000 186221 186229,.add (gramRBank left) 186223 186229]
def extractGramTail (left:Bool):=sequenceProgram (clearGramTail left) (sequenceProgram copyGramTail (program (selectTailSquare left)))

/-- Extract and stage the true low-low factor while keeping the original factor, dimensions and descriptor inputs. -/
theorem extract_gram_tail (left:Bool) (s:MachineState) (pc:s.pc=0) (n d:ℕ) (R:ℕ→ℕ→ℂ)
    (n2:2≤n) (hd:d≤n) (N:s.indices 180000=n) (D:s.indices 185150=d)
    (src:s.indices (gramRBank left)+2*(n*n)≤s.indices 31)
    (words:∀ i<n,∀ j<n,NLAPolynomialDegree.readComplex s.memory (s.indices (gramRBank left)) (j*n+i)=R i j):
    let q:=n-d
    let m:=tailOrder q
    ∃ t f,execute (extractGramTail left) t s=some f ∧ Halted (extractGramTail left) f ∧ t≤70*n*n+68 ∧
      f.indices 180000=m ∧ f.indices (gramRBank left)=s.indices 31+2*n ∧
      f.indices (gramRBank left)+2*(m*m)=f.indices 31 ∧ f.indices 186224=n ∧ f.indices 186225=s.indices (gramRBank left) ∧
      (∀ i<m,∀ j<m,NLAPolynomialDegree.readComplex f.memory (f.indices (gramRBank left)) (j*m+i)=paddedTail q d R i j) ∧
      (∀ x,x<s.indices 31 → f.memory x=s.memory x) ∧ f.indices 186202=s.indices 186202 ∧
      (∀ i:ℕ, 186000 ≤ i → i < 186128 → f.indices i=s.indices i ∧ f.registers i=s.registers i):=by
  intro q m
  let dest:=s.indices 31+2*n
  let ptr:=s.indices (gramRBank left)
  obtain ⟨u,a,clear,ha,ct,Q,M,T,N0,R0,X,ft,zero,old,ix,reg⟩:=clear_gram_tail left s pc n d N D
  let c:MachineState:={a with pc:=0}
  have inp(i:ℕ)(hi:i<n)(j:ℕ)(hj:j<n):NLAPolynomialDegree.readComplex c.memory ptr (j*n+i)=R i j:=by
    have row:=Nat.mul_le_mul_right n hj;rw [Nat.succ_mul] at row
    exact (gram_word_frame old (x:=ptr+2*(j*n+i)) (by dsimp [ptr];omega)).trans (words i hi j hj)
  obtain ⟨v,g,copy,hg,dt,values,old2,gt,gi,gr⟩:=copy_gram_tail c rfl n d ptr dest R hd Q N0 T X
    (by dsimp [ptr,dest];omega) inp zero
  let h:MachineState:={g with pc:=0}
  obtain ⟨write,hw,_⟩:=program_correct (selectTailSquare left) h rfl
  let y:=run (selectTailSquare left) h
  have gM:h.indices 186221=m:=(gi _ (by decide) (by decide)).trans M
  have gT:h.indices 186223=dest:=(gi _ (by decide) (by decide)).trans T
  have final:y.indices 180000=m ∧ y.indices (gramRBank left)=dest:=by
    cases left <;> simp [y,run,selectTailSquare,gramRBank,applyAssignment,destination,value,gM,gT]
  have yi(i:ℕ)(o:i∉(selectTailSquare left).map destination):y.indices i=g.indices i:=by
    apply run_index_outside;intro z hz eq;exact o (List.mem_map.mpr ⟨z,hz,eq.symm⟩)
  have ym:y.memory=g.memory:=run_memory (selectTailSquare left) h
  have yr:y.registers=g.registers:=run_reals (selectTailSquare left) h
  have z31:y.indices 31=dest+2*(m*m):=(yi _ (by cases left <;> decide)).trans (gt.trans ft)
  have kept (i:ℕ)(hi : 186000 ≤ i)(lo : i < 186220):y.indices i=s.indices i:=by
    apply (yi i (by cases left <;> simp [selectTailSquare,gramRBank,destination] <;> omega)).trans
    exact (gi i (by omega) (by omega)).trans (ix i (by omega) (Or.inl lo))
  have size:m≤n:=by dsimp [m,q,tailOrder];omega
  have qn:q≤n:=by dsimp [q];omega
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ clear ha (execute_sequence _ _ _ _ _ _ _ copy hg write),
    halted_sequence _ _ _ (halted_sequence _ _ _ hw),?_,final.1,final.2,?_,?_,?_,?_,?_,kept _ (by decide) (by decide),?_⟩
  · change u+1+(v+1+3)≤_
    change u≤8*(m*m)+23 at ct
    change v≤q*(12*q+16)+33 at dt
    nlinarith [Nat.mul_le_mul size size,Nat.mul_le_mul qn qn]
  · change y.indices (gramRBank left)+2*(m*m)=y.indices 31;rw [final.2,z31]
  · exact (yi _ (by cases left <;> decide)).trans ((gi _ (by decide) (by decide)).trans N0)
  · exact (yi _ (by cases left <;> decide)).trans ((gi _ (by decide) (by decide)).trans R0)
  · intro i hi j hj;change NLAPolynomialDegree.readComplex y.memory (y.indices (gramRBank left)) (j*m+i)=_
    rw [ym,final.2];exact values i hi j hj
  · intro x hx;have range:x<dest:=by dsimp[dest];omega
    exact (congrFun ym x).trans ((old2 x range).trans (old x range))
  · intro i lo hi;exact ⟨kept i lo (by omega),(congrFun yr i).trans ((gr i (by omega)).trans (reg i (by omega)))⟩
end NLARootBatch.MomentConstruction
end
