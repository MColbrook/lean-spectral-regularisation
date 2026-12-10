module

public import SpectralRegularisation.Implementation.RootBatchReferenceSelectedSourceRecordWork
public import SpectralRegularisation.Implementation.RootBatchReferenceObservedBitsWork
public import SpectralRegularisation.Implementation.RootBatchContiguousPrecisionGroupsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.Packed NLARootBatch.ReferencePrecision NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups NLARootIndividualReference NLARootLocalStagePotential NLAIndividualReferenceSelector
open scoped Matrix.Norms.L2Operator
/-- The genuine reference spectrum supplies the separation and radius for both
orientations of each directory run. The target only supplies its own radius. -/
theorem observed_group_poles {p : Parameters} {A base : CMatrix p.n} {k r l : ℕ}
    {first ready selected : MachineState} (obs : RoundObservation p A base k first ready selected)
    (flag : selected.indices 114016=2) (D : SourceData p.n r l) (values : D.eigenvals=physicalValues p.n first)
    (left : Bool) :
    let lv:=fun i : Fin p.n=>recordLevel p.L (weight ready i)
    let lev:=orderedLevel lv
    ∀ g : Fin (groupCount lev),
      let b:=2^groupLevel lev g
      let poles:=groupPole left D lv (runStart lev g)
      (∀ i,i<groupSize lev g → ∀ j,j<groupSize lev g → i≠j → (groupScale b)⁻¹≤‖poles i-poles j‖) ∧
      (∀ i,i<groupSize lev g → ‖poles i‖≤2) := by
  intro lv lev g b poles
  let lbl (i : Fin (groupSize lev g)):=sortedPermutation lv (column lev g i)
  have pole (i : Fin (groupSize lev g)) : poles i=sourcePole left D (lbl i) :=by
    have span : runStart lev g+i.val<p.n:=(column lev g i).isLt
    simp only [poles,groupPole,dif_pos span];rfl
  have orig (i : Fin (groupSize lev g)) : recordBits p.L (weight ready (lbl i))=b :=by
    change 2^(lev (column lev g i))=2^groupLevel lev g
    rw [column_level lev (ordered_level_antitone lv)]
  have idiff (i j : Fin (groupSize lev g)) (diff : i.val≠j.val) : lbl j≠lbl i :=by
    intro eq
    have q:=(sortedPermutation lv).injective eq
    have v:=congrArg Fin.val q
    change runStart lev g+j.val=runStart lev g+i.val at v
    omega
  have sizes:=NLASeedOriginalCompleteMath.nodes_norm _ _ _ _ obs.left_inverse obs.diagonalization obs.ledger.norm
  constructor
  · intro i hi j hj diff
    let a : Fin (groupSize lev g):=⟨i,hi⟩
    let c : Fin (groupSize lev g):=⟨j,hj⟩
    have sep:=NLASpectralBounds.nearestGap_positive_attained_minimum (physicalValues p.n first) obs.injective (lbl a)
      (NLASpectralBounds.fin_has_other_index p.order (lbl a))
    let gap:=NLASpectralBounds.nearestGap (physicalValues p.n first) (lbl a)
    have h:= (observed_batch_precision obs flag).2.2 (lbl a)
    let M:=‖basisProjector (physicalX p.n first) (physicalW p.n first) (lbl a)‖
    change (2:ℝ)^(20*Nat.clog 2 (2*p.n))*(max 1 (2*M)*max 1 gap⁻¹) ≤ (2:ℝ)^recordBits p.L (weight ready (lbl a)) at h
    have lo: (1:ℝ)≤(2:ℝ)^(20*Nat.clog 2 (2*p.n)):=one_le_pow₀ (by norm_num)
    have gm:0≤max 1 gap⁻¹:=zero_le_one.trans (le_max_left ..)
    have core:gap⁻¹≤(2:ℝ)^b:=by
      rw [orig a] at h
      have c1:=mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) (2*M)) gm
      have c2:=mul_le_mul_of_nonneg_right lo (mul_nonneg (zero_le_one.trans (le_max_left (1:ℝ) (2*M))) gm)
      nlinarith only [h,c1,c2,le_max_right (1:ℝ) gap⁻¹]
    have sc : (groupScale b)⁻¹≤gap:=by
      have gpos : 0<gap:=sep.1
      have z:0<(2:ℝ)^b:=by positivity
      have h1:=inv_anti₀ (inv_pos.mpr gpos) core
      simpa only [inv_inv,groupScale,Nat.cast_pow,Nat.cast_ofNat] using h1
    have dist:=sc.trans (sep.2.2 (lbl c) (idiff a c diff))
    change (groupScale b)⁻¹≤‖poles a-poles c‖
    rw [pole a,pole c]
    cases left
    · simpa only [sourcePole,Bool.false_eq_true,if_false,values] using dist
    · simp only [sourcePole,if_true,values]
      rw [←star_sub,norm_star];exact dist
  · intro i hi
    let a : Fin (groupSize lev g):=⟨i,hi⟩
    change ‖poles a‖≤2
    rw [pole a]
    cases left <;> simpa [sourcePole,values] using (sizes (lbl a))
end NLARootBatch.ReferenceTransport
end
