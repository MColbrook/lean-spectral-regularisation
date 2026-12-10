module

public import SpectralRegularisation.Implementation.RootBatchReferenceListedSourceChunkWork
public import SpectralRegularisation.Implementation.RootBatchReferenceFeatureTableAddressesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.GroupDriver

structure FeatureTablePrefix {n r:ℕ} (x:Fin n→ℂ) (U:Fin n→Fin r→ℂ) (xs:List (Fin n))
    (h:ℕ) (I:GridKey) (s B:ℕ) (a:MachineState) (pos:ℕ) (m:MachineState):Prop where
  flat:m.indices 191102*r+m.indices 191103=pos
  column:r=0 ∨ m.indices 191103<r
  data:∀ i (lt:i<xs.length) (c:Fin r) (e:ℕ),e<s → i*r+c.val<pos →
    NLAPolynomialDegree.readComplex m.memory B ((i*r+c.val)*s+e)=cellFeature x U h I c e xs[i]
  old:∀ z,z<B ∨ B+2*(pos*s)≤z → m.memory z=a.memory z
  ix:∀ q,srcIxKept q → m.indices q=a.indices q
  re:∀ q,srcReKept q → m.registers q=a.registers q

theorem feature_table_step {n r h s B:ℕ} (left:Bool) (x:Fin n→ℂ) (U:Fin n→Fin r→ℂ) (xs:List (Fin n))
    (I:GridKey) (a:MachineState) (ptr:a.indices 191100=B) (widthR:a.indices 191106=r) (terms:a.indices 191105=s)
    (rank:a.indices (savedLowRank left)=r) (source:StoredOrdinals xs (a.indices 190482) a.memory)
    (listRoom:a.indices 190482+xs.length≤B) (nodeRoom:a.indices (savedLowRank left+3)+2*n≤B)
    (matrixRoom:a.indices (savedLowRank left+1)+2*(n*r)≤B)
    (belongs:∀ i,i∈xs → sourceKey (cellWidth h) (x i)=I)
    (pole:∀ i:Fin n,NLAPolynomialDegree.readComplex a.memory (a.indices (savedLowRank left+3)) i.val=x i)
    (mat:∀ (i:Fin n) (j:Fin r),NLAPolynomialDegree.readComplex a.memory (a.indices (savedLowRank left+1)) (i.val*r+j.val)=U i j)
    (center:cellCenterAt a=cellCenter (cellWidth h) I) (width:a.registers 190414=cellWidth h):
    StepContract (listedSourceChunk left) (xs.length*r) (FeatureTablePrefix x U xs h I s B a)
      (fun _=>14*s+11*Nat.clog 2 (n+1)+74):=by
  intro pos valid m head hist
  have row:m.indices 191102<xs.length:=feature_pair_row (hist.flat.trans_lt valid)
  have cfit:m.indices 191103<r:=by
    rcases hist.column with z|fit
    · simp [z] at valid
    · exact fit
  let ci:Fin r:=⟨_,cfit⟩
  have side (j:ℕ) (jv:j=0 ∨ j=1 ∨ j=3):m.indices (savedLowRank left+j)=a.indices (savedLowRank left+j):=by
    apply hist.ix;rcases jv with rfl|rfl|rfl <;> cases left <;> decide
  have wds:StoredOrdinals xs (m.indices 190482) m.memory:=by
    rw [hist.ix 190482 (by decide)];exact source.transport fun y _ high=>hist.old y (Or.inl (lt_of_lt_of_le high listRoom))
  have nd (i:Fin n):NLAPolynomialDegree.readComplex m.memory (m.indices (savedLowRank left+3)) i.val=x i:=by
    rw [side 3 (by simp),←pole i];apply read_complex_words <;> apply hist.old <;> left <;> have:=i.isLt <;> omega
  have ma (i:Fin n) (j:Fin r):NLAPolynomialDegree.readComplex m.memory (m.indices (savedLowRank left+1)) (i.val*r+j.val)=U i j:=by
    have b:=Nat.mul_le_mul_right r i.isLt
    change (i.val+1)*r≤n*r at b;rw [Nat.add_mul,Nat.one_mul] at b
    rw [side 1 (by simp),←mat i j];apply read_complex_words <;> apply hist.old <;> left <;> have:=j.isLt <;> omega
  have cc:cellCenterAt m=cellCenter (cellWidth h) I:=by rw [←center];apply Complex.ext <;> first | exact hist.re 190412 (by decide) | exact hist.re 190413 (by decide)
  obtain ⟨u,f,go,hf,cap,data,old,next,fit,amount,idx,unit,fi,fr⟩:=listed_source_chunk left x U xs I m head.pc wds row cfit
    (by simpa using (side 0 (by simp)).trans rank) ((hist.ix _ (by decide)).trans widthR) ((hist.ix _ (by decide)).trans terms)
    belongs nd ma cc ((hist.re _ (by decide)).trans width)
  have ar:m.indices 191100=B:=(hist.ix _ (by decide)).trans ptr
  have posWord:m.indices 181220=pos:=head.number
  simp only [ar,posWord] at data old
  have fixed(q:ℕ)(different:q≠181220):(afterGroup f).indices q=f.indices q:=by simp [afterGroup,Function.update_apply,different]
  refine ⟨u,f,go,hf,idx.trans head.number,amount.trans head.count,unit.trans head.one,?_,cap⟩
  constructor
  · rw [fixed _ (by decide),fixed _ (by decide),next,hist.flat]
  · apply Or.inr;rw [fixed _ (by decide)];exact fit
  · intro i il j e et past
    change NLAPolynomialDegree.readComplex f.memory B _=_
    rcases Nat.eq_or_lt_of_le (show i*r+j.val≤pos by omega) with now|before
    · have eq:=feature_pair_inj j.isLt cfit (now.trans hist.flat.symm)
      have ie:i=m.indices 191102:=eq.1
      have je:j=ci:=Fin.ext eq.2
      subst i;subst j
      rw [hist.flat,←chunk_flat_read]
      exact data e et
    · have span:=data_before_chunk B pos s before et
      have rr:=read_complex_words (a:=m.memory) (b:=f.memory) B ((i*r+j.val)*s+e)
        (old _ (Or.inl (by omega))) (old _ (Or.inl span))
      exact rr.trans (hist.data i il j e et before)
  · intro y safe
    change f.memory y=a.memory y
    have endEq:B+2*((pos+1)*s)=B+2*(pos*s)+2*s:=by rw [Nat.add_mul,Nat.one_mul,Nat.mul_add];omega
    rw [endEq] at safe
    have small:B≤B+2*(pos*s):=by omega
    exact (old y (by omega)).trans (hist.old y (by omega))
  · intro q ok
    exact (fixed q (by intro eq;subst q;exact ok.2.2.1 (by decide))).trans ((fi q ok).trans (hist.ix q ok))
  · intro q ok;exact (fr q ok).trans (hist.re q ok)
end NLARootBatch.MomentGeometry
end
