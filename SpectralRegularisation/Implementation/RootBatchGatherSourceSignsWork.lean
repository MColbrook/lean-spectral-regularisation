module

public import SpectralRegularisation.Implementation.RootBatchGatherIdentityWork
public import SpectralRegularisation.Implementation.RootBatchGatherSignsWork
public import SpectralRegularisation.Implementation.RootBatchContiguousRowsWork

@[expose] public section

/-! The selected labels and sign observations for the actual cofactor
rows and columns. A nonzero computed transfer pairing supplies
strictly positive observation energy for both sign passes. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Gather
open DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors NLAResolventVectorAccuracy

theorem positive_energies {n r s : ℕ} (D : SourceData n r s) (z : ℂ) (c : Fin r) (l : Fin s)
    (pair : sourcePairing D z c l≠0) :
    0<∑ j,Complex.normSq (sourceLeft D z l 0 j) ∧ 0<∑ j,Complex.normSq (sourceRight D z c j 0) := by
  have nonzero : ∃ j,sourceLeft D z l 0 j*sourceRight D z c j 0≠0:=by
    by_contra! h
    apply pair
    unfold sourcePairing
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero (fun j _=>h j)
  obtain ⟨j,hj⟩:=nonzero
  obtain ⟨hl,hr⟩:=mul_ne_zero_iff.mp hj
  constructor
  · exact Finset.sum_pos' (fun i _=>Complex.normSq_nonneg _) ⟨j,Finset.mem_univ _,Complex.normSq_pos.mpr hl⟩
  · exact Finset.sum_pos' (fun i _=>Complex.normSq_nonneg _) ⟨j,Finset.mem_univ _,Complex.normSq_pos.mpr hr⟩

theorem gather_source_signs (a : MachineState) (pc : a.pc=0) (D : SourceData (a.indices 0) 1 1)
    (z : Fin (a.indices 0)→ℂ) (T : ℝ) (rows : ContiguousRows D z a)
    (hm : 1≤a.indices 107700) (scores : a.indices 114011+2*a.indices 0≤a.indices 31)
    (threshold : a.registers 114001=4*T) (tp : 0≤T)
    (nonneg : ∀ i,0≤candidateRatio D z (rankOnePick D z) i)
    (words : ∀ i : Fin (a.indices 0),NLAPolynomialDegree.readComplex a.memory (a.indices 114011) i.val=
      ((candidateRatio D z (rankOnePick D z) i^2:ℝ):ℂ))
    (enough : a.indices 107700≤(markedLabels (candidateRatio D z (rankOnePick D z)) T).length)
    (pair : ∀ i,sourcePairing D (z i) 0 0≠0) :
    ∃ (len : (selectedRows a).length=a.indices 107700) (k ticks : ℕ) (logic f : MachineState),
      execute gatheredSigns ticks a=some f ∧ Halted gatheredSigns f ∧
      ticks≤8*a.indices 0+(3424*a.indices 0+33)*a.indices 107700+33 ∧
      NLAMemoryBaseCompiler.CoreRel 110900 110901 (a.indices 31) logic f ∧
      (∀ x,x<a.indices 31→f.memory x=a.memory x) ∧
      (∀ i,4*T<candidateRatio D z (rankOnePick D z) (actualLabel a i len)) ∧
      ComputedSignDirections true (fun _ : Fin (a.indices 107700)=>(1:ℝ))
        (fun j i=>sourceLeft D (z (actualLabel a i len)) 0 0 j)
        (fun j i=>sourceRight D (z (actualLabel a i len)) 0 j 0) logic.memory k := by
  let est:=candidateRatio D z (rankOnePick D z)
  have flags:=flag_from_score a est T tp nonneg threshold words
  have ids:=selected_eq a rfl est T flags
  have len : (selectedRows a).length=a.indices 107700:=by rw [ids,List.length_map,List.length_take,Nat.min_eq_left enough]
  have obsL (i : Fin (a.indices 107700)) (j : Fin (a.indices 0)) :
      observation a (a.indices 113611) i j=sourceLeft D (z (actualLabel a i len)) 0 0 j:=rows.left (actualLabel a i len) j
  have obsR (i : Fin (a.indices 107700)) (j : Fin (a.indices 0)) :
      observation a (a.indices 113612) i j=sourceRight D (z (actualLabel a i len)) 0 j 0:=rows.right (actualLabel a i len) j
  have energies (i : Fin (a.indices 107700)):=positive_energies D (z (actualLabel a i len)) 0 0 (pair _)
  have nh : 1≤a.indices 0:=by have:=D.dimension;omega
  obtain ⟨k,t,lg,f,ex,h,ct,rel,early,signs⟩:=gather_signs a pc hm nh
    (by simpa only [Nat.mul_assoc] using rows.leftLive) (by simpa only [Nat.mul_assoc] using rows.rightLive)
    scores len (fun i=>by simpa only [obsL] using (energies i).1) (fun i=>by simpa only [obsR] using (energies i).2)
  refine ⟨len,k,t,lg,f,ex,h,ct,rel,early,?_,?_⟩
  · intro i
    have f:=label_flag _ _ _ _ (selected_get_mem a i len)
    have id:=flags (actualLabel a i len)
    exact of_decide_eq_true (id.symm.trans f)
  · simpa only [obsL,obsR] using signs
end NLARootBatch.Gather
end
