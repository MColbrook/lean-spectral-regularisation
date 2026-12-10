module

public import SpectralRegularisation.Implementation.RootRecurrentRawSelectorWork
public import SpectralRegularisation.Implementation.RootFirstIndividualGainWindowWork

@[expose] public section

/-! The minimum argument follows stored_score_identity of RootFirstIndividualGainWindowWork.
The eigensystem and inverse now come from the reference installed after an update. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRecurrentSelector
open Matrix DeterministicSpectralRegularisation NLAIndividualReferenceSelector
  NLARootIndividualReference NLAIndividualReferenceSelectorGapMath
open scoped Matrix.Norms.L2Operator BigOperators

theorem computed_gap {n : ℕ} (hn : 2≤n) (s : MachineState) (node : Fin n→ℂ)
    (read : ∀ i : Fin n,NLAPolynomialDegree.readComplex s.memory (s.indices 114001) i.val=node i)
    (inj : Function.Injective node) (i : Fin n) :
    gapSq n s.memory (s.indices 114001) i=(NLASpectralBounds.nearestGap node i)^2 := by
  obtain ⟨gp,⟨j,hji,hit⟩,lo⟩:=NLASpectralBounds.nearestGap_positive_attained_minimum node inj i
    (NLASpectralBounds.fin_has_other_index hn i)
  obtain ⟨_,⟨k,hk,hki,kHit⟩,lower⟩:=NLAIndividualReferenceSelectorGapMath.gapSq_attained n hn s.memory (s.indices 114001) i i.isLt
  have sq (j : Fin n) : distanceSq s.memory (s.indices 114001) i j=‖node i-node j‖^2:=by
    simp only [distanceSq,read i,read j,Complex.normSq_eq_norm_sq]
  apply le_antisymm
  · rw [hit];exact (lower j j.isLt (fun eq=>hji (Fin.ext eq))).trans_eq (sq j)
  · let j : Fin n:=⟨k,hk⟩
    have ne : j≠i:=fun eq=>hki (congrArg Fin.val eq)
    rw [kHit,sq j]
    exact pow_le_pow_left₀ gp.le (lo j ne) 2

theorem intrinsic_score {n : ℕ} (hn : 2≤n) (a s : MachineState) (dim : s.indices 0=n)
    (inj : Function.Injective (physicalValues n a))
    (words : ∀ i : Fin n,
      NLAPolynomialDegree.readComplex s.memory (s.indices 114001) i.val=physicalValues n a i ∧
      NLAPolynomialDegree.readComplex s.memory (s.indices 114002) i.val=(columnNormSq n a i:ℂ) ∧
      NLAPolynomialDegree.readComplex s.memory (s.indices 114003) i.val=(rowNormSq n a i:ℂ)) (i : Fin n) :
    score s i=(‖basisProjector (physicalX n a) (physicalW n a) i‖ /
      NLASpectralBounds.nearestGap (physicalValues n a) i)^2 := by
  have gap:=computed_gap hn s _ (fun j=>(words j).1) inj i
  have pos:=(NLASpectralBounds.nearestGap_positive_attained_minimum _ inj i
    (NLASpectralBounds.fin_has_other_index hn i)).1
  have aa:=congrArg Complex.re (words i).2.1
  have bb:=congrArg Complex.re (words i).2.2
  change s.memory (s.indices 114002+2*i.val)=columnNormSq n a i at aa
  change s.memory (s.indices 114003+2*i.val)=rowNormSq n a i at bb
  simp only [score,dim,gap,ite_eq_right (ne_of_gt (sq_pos_of_pos pos)),aa,bb,div_pow,
    basisProjector_square_norm,columnNormSq,rowNormSq,Complex.normSq_eq_norm_sq]

end NLARootRecurrentSelector
end
