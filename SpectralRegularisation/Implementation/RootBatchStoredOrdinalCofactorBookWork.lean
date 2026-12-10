module

public import SpectralRegularisation.Implementation.RootBatchOrdinalLaneProgressWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootGeneralCandidate
open scoped Matrix.Norms.L2Operator
structure StoredCofactorBook {n r s m:ℕ} (D:SourceData n r s) (z:Fin n→ℂ) (p:Selected D z) (ids:Fin m→Fin n) (a:MachineState):Prop where
  rightWidth:a.indices 177016=r
  leftWidth:a.indices 177017=s
  amount:a.indices 177004=m
  scale:∀ (side:Bool) (j:Fin m),
    originalScaleOK D z p side (ids j) (a.memory (a.indices (savedScalePort side)+j.val))
  row:∀ (side:Bool) (j:Fin m) (k:ℕ),k<(if side then s else r) →
    NLAPolynomialDegree.readComplex a.memory (a.indices (sourcePort side 177018)) (j.val*(if side then s else r)+k)=
      originalOutputWord D z p side (ids j) (a.memory (a.indices (savedScalePort side)+j.val)) k
theorem book_of_published_rows {n r s m:ℕ} {D:SourceData n r s} {z:Fin n→ℂ} {p:Selected D z} {lab:ℕ→Fin n} {a:MachineState}
    (right:a.indices 177016=r) (left:a.indices 177017=s) (count:a.indices 177004=m)
    (data:∀ side:Bool,TargetRowsDone a.memory (a.indices (sourcePort side 177018)) (a.indices (savedScalePort side)) (if side then s else r) m
        (fun j=>originalScaleOK D z p side (lab j)) (fun j=>originalOutputWord D z p side (lab j))):
    StoredCofactorBook D z p (fun j:Fin m=>lab j.val) a:=by
  refine ⟨right,left,count,?_,?_⟩
  · intro side j;obtain ⟨P,scale,good,_⟩:=data side j.val j.isLt;rw [scale];exact good
  · intro side j k inside;obtain ⟨P,scale,_,words⟩:=data side j.val j.isLt;rw [scale]
    apply Eq.trans _ (words _ inside)
    apply Complex.ext <;> simp only [NLAPolynomialDegree.readComplex,ordinalRow] <;> congr 1 <;> ring
end NLARootBatch.Packed
end
