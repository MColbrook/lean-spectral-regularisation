module

public import SpectralRegularisation.Implementation.RootBatchReferencePairOperandAddressesWork
public import SpectralRegularisation.Implementation.RootBatchReferenceFeatureTableAddressesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 800000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLARootBatch.Packed

theorem stored_pair_inputs {n d p floor top rp sp h g F P q α β:ℕ}
    {x:Fin (n-d)→ℂ}{i j:Fin (n-d)}{R:ℕ→ℕ→ℂ} (old a:MachineState)
    (I:PublishedWindow p floor rp top x h i R old.memory) (J:PublishedWindow p floor sp top x g j R old.memory)
    (depth:h≤g) (rep:Fin (n-d)) (active:rep∈I.rows) (src:sourceKey (cellWidth g) (x rep)=sortedRankCell x g j)
    (ports:PairOperandPorts a (n-d) q h i.val g j.val α β F P I.cols.length I.rows.length I.invPtr J.colPtr J.cols.length)
    (tag:α<q) (tar:β<q) (physicalF:ℕ→ℂ) (coarse:ℕ→ℕ→ℂ)
    (table:∀ z,z<J.cols.length → NLAPolynomialDegree.readComplex old.memory (featureSlabSlot F (n-d) q g j.val) (z*q+α)=physicalF z)
    (Ffit:featureSlabSlot F (n-d) q g j.val+2*(J.cols.length*q)≤old.indices 31)
    (cached:ComputedColumns p floor rp P q h q i I coarse old)
    (bounds:top≤old.indices 31) (previous:old.indices 31≤a.indices 192100) (current:a.indices 192100≤a.indices 31)
    (frozen:∀ z,z<old.indices 31 → a.memory z=old.memory z):
    ∃ (pos:Fin J.cols.length→Fin I.rows.length) (labels positions:ℕ→ℕ) (u v:ℕ→ℂ),
      Function.Injective pos ∧ (∀ z,I.rows[(pos z).val]=J.cols[z.val]) ∧
      (∀ z:Fin J.cols.length,labels z.val=(J.cols[z.val]).val ∧ positions z.val=(pos z).val ∧ u z.val=physicalF z.val ∧
        ‖v z.val-(4:ℂ)*∑ t∈Finset.range I.cols.length,(⟨I.M false (pos z).val t,I.M true (pos z).val t⟩:ℂ)*coarse β t‖≤16*rowTolerance n (momentPackingBits n p)) ∧
      PairMomentOperands a J.cols.length u v labels positions ∧ PairMomentSourceSafe a J.cols.length labels positions:=by
  classical
  obtain ⟨pos,matchRow,inj,physicalWords⟩:=published_pair_positions I J depth rep active src
  obtain ⟨feat,prod⟩:=pair_operand_addresses ports
  let labels:=fun z=>if fit:z<J.cols.length then (J.cols[z]).val else 0
  let positions:=fun z=>if fit:z<J.cols.length then (pos ⟨z,fit⟩).val else 0
  let addr:=slotOutput P (n-d) q h i.val β I.rows.length I.cols.length
  let values:=fun z=>NLAPolynomialDegree.readComplex old.memory addr (positions z)
  have prior:old.indices 31≤a.indices 31:=previous.trans current
  have ll(z:ℕ)(zf:z<J.cols.length):J.colPtr+z<old.indices 31:=by have:=J.packed.colLive;omega
  have mm(z:ℕ)(zf:z<J.cols.length):I.invPtr+labels z<old.indices 31:=by
    have bound:labels z<n-d:=by simpa only [labels,dif_pos zf] using J.cols[z].isLt
    have:=I.invEnd;omega
  have ff(z:ℕ)(zf:z<J.cols.length):featureSlabSlot F (n-d) q g j.val+2*(z*q+α)+2≤old.indices 31:=by
    have bud:=Nat.mul_le_mul_right q zf
    change (z+1)*q≤J.cols.length*q at bud;rw [Nat.add_mul,Nat.one_mul] at bud;omega
  have pp(z:ℕ)(zf:z<J.cols.length):addr+2*positions z+2≤old.indices 31:=by
    have small:positions z<I.rows.length:=by simp only [positions,dif_pos zf];exact (pos _).isLt
    have live:=cached.live β tar;change addr+2*I.rows.length≤old.indices 31 at live;omega
  have shifted(m:ℕ→ℝ)(B z:ℕ):NLAPolynomialDegree.readComplex m (B+2*z) 0=NLAPolynomialDegree.readComplex m B z:=by
    simp only [NLAPolynomialDegree.readComplex,Nat.mul_zero,Nat.add_zero]
  refine ⟨pos,labels,positions,physicalF,values,inj,matchRow,?_,?_,?_⟩
  · intro z;refine ⟨by simp [labels],by simp [positions],rfl,?_⟩
    simpa only [values,addr,positions,dif_pos z.isLt] using cached.values β tar (pos z).val (pos z).isLt
  · refine ⟨ports.fineCount,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro z fit;rw [ports.fineList];exact (ll z fit).trans_le prior
    · intro z fit;rw [ports.inverse];exact (mm z fit).trans_le prior
    · intro z fit;rw [feat,ports.features,ports.alpha];exact (ff z fit).trans prior
    · intro z fit;rw [prod];exact (pp z fit).trans prior
    · intro z fit;rw [ports.fineList,frozen _ (ll z fit)];simpa only [labels,dif_pos fit] using (physicalWords ⟨z,fit⟩).1
    · intro z fit;rw [ports.inverse,frozen _ (mm z fit)];simpa only [labels,positions,dif_pos fit] using (physicalWords ⟨z,fit⟩).2
    · intro z fit;rw [feat,ports.features,ports.alpha,shifted,←table z fit]
      apply read_complex_words <;>apply frozen <;>have:=ff z fit <;>omega
    · intro z fit;rw [prod,shifted];apply read_complex_words <;>apply frozen <;>have:=pp z fit <;>omega
  · constructor
    · intro z fit;left;rw [ports.fineList];exact (ll z fit).trans_le previous
    · intro z fit;left;rw [ports.inverse];exact (mm z fit).trans_le previous
    · intro z fit e et;left;rw [feat,ports.features,ports.alpha];have:=ff z fit;omega
    · intro z fit e et;left;rw [prod];have:=pp z fit;change slotOutput _ _ _ _ _ _ _ _+2*positions z+e<_ ;change addr+2*positions z+e<_ ;omega
end NLARootBatch.MomentGeometry
end
