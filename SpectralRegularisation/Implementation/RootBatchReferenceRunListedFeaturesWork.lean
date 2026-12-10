module

public import SpectralRegularisation.Implementation.RootBatchReferenceFeatureTablePrefixWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.GroupDriver NLANaturalIndexCode

theorem run_listed_features {n r h s B:ℕ} (side:Bool) (x:Fin n→ℂ) (U:Fin n→Fin r→ℂ)
    (xs:List (Fin n)) (I:GridKey) (a:MachineState) (pc:a.pc=0) (count:a.indices 180012=xs.length*r)
    (row:a.indices 191102=0) (col:a.indices 191103=0) (ptr:a.indices 191100=B)
    (widthR:a.indices 191106=r) (terms:a.indices 191105=s) (rank:a.indices (savedLowRank side)=r)
    (source:StoredOrdinals xs (a.indices 190482) a.memory) (listRoom:a.indices 190482+xs.length≤B)
    (nodeRoom:a.indices (savedLowRank side+3)+2*n≤B) (matrixRoom:a.indices (savedLowRank side+1)+2*(n*r)≤B)
    (belongs:∀ i,i∈xs → sourceKey (cellWidth h) (x i)=I)
    (pole:∀ i:Fin n,NLAPolynomialDegree.readComplex a.memory (a.indices (savedLowRank side+3)) i.val=x i)
    (mat:∀ (i:Fin n) (j:Fin r),NLAPolynomialDegree.readComplex a.memory (a.indices (savedLowRank side+1)) (i.val*r+j.val)=U i j)
    (center:cellCenterAt a=cellCenter (cellWidth h) I) (width:a.registers 190414=cellWidth h):
    ∃ t f,execute (countedGroups (listedSourceChunk side)) t a=some f ∧ Halted (countedGroups (listedSourceChunk side)) f ∧
      t≤xs.length*r*(14*s+11*Nat.clog 2 (n+1)+76)+4 ∧
      (∀ i (il:i<xs.length) (c:Fin r) (e:Fin s),NLAPolynomialDegree.readComplex f.memory B ((i*r+c.val)*s+e.val)=cellFeature x U h I c e.val xs[i]) ∧
      (∀ z,z<B ∨ B+2*((xs.length*r)*s)≤z → f.memory z=a.memory z) ∧
      (∀ q,srcIxKept q → f.indices q=a.indices q) ∧ ∀ q,srcReKept q → f.registers q=a.registers q:=by
  let cost:=14*s+11*Nat.clog 2 (n+1)+74
  have index(j:ℕ)(lo:j≠181220)(hi:j≠183048):(groupStart a).indices j=a.indices j:=by
    simp [groupStart,groupSetup,run,applyAssignment,destination,value,Function.update_apply,lo,hi]
  have init:FeatureTablePrefix x U xs h I s B a 0 (groupStart a):=by
    constructor
    · rw [index _ (by decide) (by decide),index _ (by decide) (by decide),row,col];simp
    · rw [index _ (by decide) (by decide),col];omega
    · intro i il c e et impossible;omega
    · intros;rfl
    · intro q ok
      exact index q (by intro eq;subst q;exact ok.2.2.1 (by decide)) (by intro eq;subst q;exact ok.2.2.1 (by decide))
    · intros;rfl
  have step:=feature_table_step side x U xs I a ptr widthR terms rank source listRoom nodeRoom matrixRoom belongs pole mat center width
  obtain ⟨times,last,_,_,_,fin,go,hf,price⟩:=execute_counted_groups (listedSourceChunk side) (xs.length*r)
    (FeatureTablePrefix x U xs h I s B a) (fun _=>cost) step a pc count init
  have bound:times.sum≤xs.length*r*cost:=by simpa using price
  refine ⟨_,_,go,hf,?_,?_,fin.old,fin.ix,fin.re⟩
  · change times.sum+2*(xs.length*r)+4≤_
    have eq:14*s+11*Nat.clog 2 (n+1)+76=cost+2:=by dsimp [cost]
    rw [eq,Nat.mul_add];omega
  · intro i il c e
    have mul:=Nat.mul_le_mul_right r il
    change (i+1)*r≤xs.length*r at mul;rw [Nat.add_mul,Nat.one_mul] at mul
    exact fin.data i il c e.val e.isLt (by have:=c.isLt;omega)
end NLARootBatch.MomentGeometry
end
