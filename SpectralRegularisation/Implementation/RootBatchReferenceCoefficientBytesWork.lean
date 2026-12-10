module

public import SpectralRegularisation.Implementation.RootBatchReferencePhysicalPaddedWeightsWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetCoefficientSearchContextWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open NLARootBatch.LocalTarget DeterministicSpectralRegularisation NLAPolynomialDegree
theorem coefficient_read_shift (mem:ℕ→ℝ)(base i e:ℕ):
    NLAPolynomialDegree.readComplex mem (base+2*i) e=NLAPolynomialDegree.readComplex mem base (i+e):=by
  unfold NLAPolynomialDegree.readComplex
  rw [Nat.mul_add]
  simp only [Nat.add_assoc]
theorem coefficient_bytes_to_weights {k r M s τ:ℕ}(x:Fin k→ℂ)(U:Fin k→Fin r→ℂ)(c:Fin r→ℂ)(z:ℂ)(le:r≤M)
    (entry:MachineState)(mem:ℕ→ℝ)(out:ℕ):
    let T:=τ+14
    let last:=levelOutput out M s (T+1)
    let w:=tailBankWeights (v:=localMomentWidth T M s) mem out
    NearChoice x z T entry →
    (∀ h,h≤T → ∀ j,j<1681 → ∀ i,i<M → ∀ e,e<s →
      NLAPolynomialDegree.readComplex mem (blockOffset (levelOutput out M s h) j M s+2*(i*s)) e=
      paddedCoefficient x c z T h (queryLevelCell z h j) i e) →
    (entry.indices 190565=0 → NLAPolynomialDegree.readComplex mem last 0=0) →
    (∀ i:Fin k,firstFar z (x i) T=none → NLAPolynomialDegree.readComplex mem last 0=singletonCoefficient x U c z i) →
    (∀j:FeatureIndex T r s,w (physicalFeatureIndex le j)=featureWeight x U c z j) ∧
    ∀i:Fin (localMomentWidth T M s),(∀j:FeatureIndex T r s,i≠physicalFeatureIndex le j) → w i=0:=by
  classical
  intro T last w choice terms missing present
  apply observed_coefficient_weights x U c z le mem out
  · intro h o a e
    let j:=(stencilPosition o).val
    have jb:j<1681:=stencil_position_bound _
    have loc:queryLevelCell z h.val j=offsetCell 20 (sourceKey (cellWidth h.val) z) o:=by
      unfold queryLevelCell
      rw [dif_pos (stencilPosition o).isLt]
      congr 1
      exact stencil_position_word _
    have word:=terms h.val (by omega) j jb a.val a.isLt e.val e.isLt
    rw [loc] at word
    have addr:blockOffset (levelOutput out M s h.val) j M s+2*(a.val*s)=
        out+2*((h.val*1681+j)*(M*s)+a.val*s):=by unfold blockOffset levelOutput;ring
    rw [addr,coefficient_read_shift] at word
    change NLAPolynomialDegree.readComplex mem out ((h.val*1681+j)*(M*s)+(a.val*s+e.val))=_
    rw [←Nat.add_assoc];exact word
  · have addr:NLAPolynomialDegree.readComplex mem last 0=NLAPolynomialDegree.readComplex mem out ((T+1)*1681*(M*s)):=by
      change NLAPolynomialDegree.readComplex mem (out+2*((T+1)*1681*(M*s))) 0=_
      rw [coefficient_read_shift,Nat.add_zero]
    rw [←addr]
    rcases choice.1 with off|on
    · rw [missing off]
      have no:unresolvedIndices x z T=∅:=by
        ext i
        simp only [unresolvedIndices,Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
        intro h
        have q:=(choice.2.1 i).mp h
        omega
      change 0 = ∑ j ∈ unresolvedIndices x z T, lowCoordinate x U c z j
      rw [no,Finset.sum_empty]
    · obtain ⟨i,labels⟩:=choice.2.2 on
      have hit:=(choice.2.1 i).mpr ⟨on,labels⟩
      have only:unresolvedIndices x z T={i}:=by
        ext j
        simp only [unresolvedIndices,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
        rw [choice.2.1 j]
        constructor
        · intro q;exact Fin.ext (q.2.symm.trans labels)
        · rintro rfl;exact ⟨on,labels⟩
      change NLAPolynomialDegree.readComplex mem last 0=∑j∈unresolvedIndices x z T,lowCoordinate x U c z j
      rw [only,Finset.sum_singleton,present i hit];rfl
end NLARootBatch.MomentGeometry
end
