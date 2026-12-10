module

public import SpectralRegularisation.Implementation.RootBatchOrdinaryGroupFactorsWork
public import SpectralRegularisation.Implementation.RootBatchComplexMatrixTablesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARealRegisterFrames

def factorAndPack := sequenceProgram prepareGroupFactor buildBothPlanes

theorem factor_keeps_precision {a f : MachineState} {t : ℕ} (ex : execute prepareGroupFactor t a=some f) :
    f.indices 132702=a.indices 132702 ∧ ∀ k,132700≤k → f.registers k=a.registers k := by
  constructor
  · apply execute_keeps_index _ _ _ _ _ _ ex;unfold programKeepsIndex;decide +kernel
  · apply execute_keeps_large_reals _ _ _ _ _ _ ex;unfold programRealWritesBelow;decide +kernel

theorem table_source_ports {a f : MachineState} {t : ℕ} (ex : execute buildBothPlanes t a=some f) :
    f.indices 132854=a.indices 132854 ∧ f.indices 132780=a.indices 132780 ∧ f.indices 132754=a.indices 132754 ∧
    f.indices 143000=a.indices 143000 ∧ f.indices 132852=a.indices 132852 ∧ f.indices 132853=a.indices 132853 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply execute_keeps_index _ _ _ _ _ _ ex <;> unfold programKeepsIndex <;> decide +kernel

theorem physical_factor_and_pack (a : MachineState) (pc : a.pc=0) (N b : ℕ) (n1 : 1≤N)
    (budget : (2*N)^4≤2^b) (bits : a.indices 132702=26*b) (mesh : a.registers 132730=groupMesh b)
    (shift : a.registers 132731=(groupMantissa b:ℝ)) (radix : a.registers 132732=((2^(26*b):ℕ):ℝ))
    (src : a.indices 15+2*(a.indices 0*a.indices 1)≤a.indices 31) :
    ∃ t f q,∃ U : ℕ→ℕ→ℂ,execute factorAndPack t a=some f ∧ Halted factorAndPack f ∧
      t≤2200*(a.indices 0+1)*(a.indices 1+1)^2+
        2*(a.indices 0*q*(7*(26*b)+26)+4*a.indices 0+q*(15*a.indices 0+12)+34)+2 ∧
      q≤min (a.indices 0) (a.indices 1) ∧ f.indices 132852=a.indices 0 ∧ f.indices 132853=q ∧
      f.indices 143000=a.indices 1 ∧ f.indices 132754=a.indices 15 ∧
      (∀ i<a.indices 0,∀ k<q,NLAPolynomialDegree.readComplex f.memory (f.indices 132854) (i*q+k)=U i k ∧ ‖U i k‖≤1) ∧
      (∀ i<a.indices 0,∀ j<a.indices 1,NLAPolynomialDegree.readComplex a.memory (a.indices 15) (i*a.indices 1+j)=
        ∑ k∈Finset.range q,U i k*NLAPolynomialDegree.readComplex f.memory (f.indices 132780) (k*a.indices 1+j)) ∧
      (∀ p,Resident (26*b) (a.indices 0) q (groupMantissa b:ℤ) (fun i j=>meshInt (complexPlane p (U i j)) (groupMesh b))
        (f.indices (planeColumn p)) (f.indices (planeBias p)) f.memory) ∧
      (∀ p,f.indices (planeColumn p)+q≤f.indices 31 ∧ f.indices (planeBias p)+a.indices 0≤f.indices 31) ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) := by
  obtain ⟨t,g,q,fg,hf,ct,qle,rows,width,rankWidth,orig,usp,hsp,fac,amp,old,room⟩:=ordinary_group_factors a pc src
  let c:={g with pc:=0}
  let U:=fun i k=>NLAPolynomialDegree.readComplex g.memory (g.indices 132854) (i*q+k)
  have occ:=factor_keeps_precision fg
  obtain ⟨u,f,pack,hp,cp,front,tables,sizes,keep⟩:=pack_complex_matrix c rfl N b (a.indices 0) q U rows width n1 budget
    (occ.1.trans bits) ((occ.2 _ (by decide)).trans mesh) ((occ.2 _ (by decide)).trans shift)
    ((occ.2 _ (by decide)).trans radix) usp (fun _ _ _ _=>rfl) amp
  obtain ⟨pu,ph,pa,pw,pd,pq⟩:=table_source_ports pack
  have actualU (i : ℕ) (hi : i<a.indices 0) (k : ℕ) (hk : k<q) :
      NLAPolynomialDegree.readComplex f.memory (f.indices 132854) (i*q+k)=U i k := by
    have row : i*q+q≤a.indices 0*q:=by rw [←Nat.succ_mul];exact Nat.mul_le_mul_right _ hi
    rw [pu];apply NLALocalIterationMixedMomentGeometry.complex_prefix _ _ _ _ _ keep;change g.indices 132854+2*(i*q+k)+2≤g.indices 31;omega
  have actualH (k j : ℕ) (hk : k<q) (hj : j<a.indices 1) :
      NLAPolynomialDegree.readComplex f.memory (f.indices 132780) (k*a.indices 1+j)=
      NLAPolynomialDegree.readComplex g.memory (g.indices 132780) (k*a.indices 1+j):=by
    have row : k*a.indices 1+a.indices 1≤a.indices 1*a.indices 1:=by rw [←Nat.succ_mul];exact Nat.mul_le_mul_right _ (hk.trans_le (qle.trans (min_le_right ..)))
    rw [ph];apply NLALocalIterationMixedMomentGeometry.complex_prefix _ _ _ _ _ keep
    change g.indices 132780+2*(k*a.indices 1+j)+2≤g.indices 31;rw [Nat.mul_assoc] at hsp;omega
  refine ⟨_,_,q,U,execute_sequence _ _ _ _ _ _ _ fg hf pack,halted_sequence _ _ _ hp,by omega,qle,
    pd.trans rows,pq.trans width,pw.trans rankWidth,pa.trans orig,fun i hi k hk=>⟨actualU i hi k hk,amp i hi k hk⟩,?_,tables,sizes,?_⟩
  · intro i hi j hj;have row : i*a.indices 1+a.indices 1≤a.indices 0*a.indices 1:=by rw [←Nat.succ_mul];exact Nat.mul_le_mul_right _ hi
    have base:=fac i hi j hj;rw [orig,NLALocalIterationMixedMomentGeometry.complex_prefix _ _ _ _ _ old (by omega)] at base
    apply base.trans;apply Finset.sum_congr rfl;intro k hk
    change U i k*NLAPolynomialDegree.readComplex g.memory (g.indices 132780) (k*a.indices 1+j)=U i k*NLAPolynomialDegree.readComplex f.memory (f.indices 132780) (k*a.indices 1+j)
    rw [actualH k j (Finset.mem_range.mp hk) hj]
  · intro x hx
    exact (keep x (hx.trans_le room)).trans (old x hx)
end NLARootBatch.Packed
end
