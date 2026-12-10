module

public import SpectralRegularisation.Implementation.RootBatchWidenConfiguredTablesWork
public import SpectralRegularisation.Implementation.RootBatchCompatibleHeadTailIdentityWork
public import SpectralRegularisation.Implementation.RootBatchTargetMomentSourceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace NLARootBatch.MomentEmbed
open NLALocalIterationMixedMomentExecutionData NLALocalIterationMixedMomentContraction
theorem physical_head_tail_form {n m C G H B S:ℕ}{old new:ℕ→ℝ}(tables:EmbeddedTables n m C G H B S old new)(i:Fin n):
    (rowForm (m+1) B S i.val new).re=old (H+i.val)+(rowForm m C G i.val old).re:=by
  let coeff:Fin (m+1)→ℂ:=fun j=>memWord new B (i.val*(m+1)+j.val)
  let gram:Fin (m+1)→Fin (m+1)→ℂ:=fun j l=>memWord new S (i.val*((m+1)*(m+1))+j.val*(m+1)+l.val)
  have fit:(rowForm (m+1) B S i.val new)=quadraticForm gram coeff:=by
    unfold rowForm quadraticForm coeff gram memWord
    simp only [Nat.mul_comm _ i.val,Nat.mul_comm (m+1)]
  have c (j:Fin (m+1)):coeff j=expandedCoeff old C m i.val j.val:=tables.coeff _ _ i.isLt j.isLt
  have g (j l:Fin (m+1)):gram j l=expandedGram old G H m i.val j.val l.val:=tables.gram _ _ _ i.isLt j.isLt l.isLt
  rw [fit,head_tail_real gram coeff (old (H+i.val)) (g 0 0) (c 0) (fun j=>g 0 j.succ) (fun j=>g j.succ 0)]
  congr 1
  have sub:quadraticForm (fun i j:Fin m=>gram i.succ j.succ) (fun i:Fin m=>coeff i.succ)=rowForm m C G i.val old:=by
    unfold rowForm quadraticForm
    apply Finset.sum_congr rfl;intro j _
    apply Finset.sum_congr rfl;intro l _
    change star (coeff j.succ)*gram j.succ l.succ*coeff l.succ=_
    rw [c j.succ,c l.succ,g j.succ l.succ]
    simp only [expandedCoeff,expandedGram,Fin.val_succ]
    rw [show i.val*m+j.val=m*i.val+j.val by ring,show i.val*m+l.val=m*i.val+l.val by ring,show (m*i.val+j.val)*m+l.val=m*m*i.val+m*j.val+l.val by ring]
  exact congrArg Complex.re sub
end NLARootBatch.MomentEmbed
end
