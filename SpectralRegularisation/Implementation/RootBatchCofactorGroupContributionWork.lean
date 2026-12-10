module

public import SpectralRegularisation.Implementation.RootBatchOriginalAfterTransformWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANodewiseQuotient

def transformedContribution (left : Bool) :=sequenceProgram (groupTransform left) groupContribution

theorem pending_triangular_after_transform {a f : MachineState} {left : Bool} {t N b d rows : ℕ} {mat : Bool→ℕ→ℕ→ℝ}
    (ex : execute (groupTransform left) t a=some f) (front : a.indices 31≤f.indices 31)
    (old : ∀ x,x<a.indices 31 → f.memory x=a.memory x) (table : ResidentR a N b d rows mat) :
    ResidentR f N b d rows mat := by
  obtain ⟨ix,regs⟩:=thin_transform_frame left ex
  have col (p : Bool) : f.indices (nextColumn p)=a.indices (nextColumn p):=by apply ix <;> cases p <;> decide
  have bias (p : Bool) : f.indices (nextBias p)=a.indices (nextBias p):=by apply ix <;> cases p <;> decide
  refine ⟨(ix 132701 (by decide) (by decide)).trans table.count,(ix 132810 (by decide) (by decide)).trans table.height,
    (ix 132702 (by decide) (by decide)).trans table.bits,(regs 132730 (by decide)).trans table.mesh,
    (regs 132731 (by decide)).trans table.limit,(regs 132732 (by decide)).trans table.radix,(regs 132817 (by decide)).trans table.place,
    table.positive,table.small,table.budget,table.bounds,?_,?_,?_⟩
  · intro p;rw [col];exact (table.cs p).trans front
  · intro p;rw [bias];exact (table.bs p).trans front
  · intro p;rw [col,bias];exact (table.data p).transport _ (table.cs p) (table.bs p) old

/-- One target, one active group. This program begins with the original
normalized cofactor row, forms H times that row on the RAM, computes the
selected coordinates and immediately accumulates their triangular contribution. -/
theorem selected_group_from_cofactor {a : MachineState} (left : Bool) {N b rows w d : ℕ} {basis triang : Bool→ℕ→ℕ→ℝ}
    (pc : a.pc=0) (pending : PendingThin a N b rows w basis) (table : ResidentR a N b d rows triang)
    (z : ℂ) (poles : ℕ→ℂ) (source : SourceGroupRows a rows w basis z poles)
    (small : w≤a.indices 143000) (hSpan : a.indices 132780+2*a.indices 143000*a.indices 143000≤a.indices 31)
    (vSpan : compactRowBase a left+2*a.indices 143000≤a.indices 31)
    (start : a.indices 132752=0) (one : a.indices 132758=1) (scale : a.registers 132734=groupScale b)
    (nz : ∀ i<rows,z≠poles i) (spacing : ∀ i<rows,∀ j<rows,i≠j → (groupScale b)⁻¹≤‖poles i-poles j‖)
    (sumSpan : a.indices 132797+2*d≤a.indices 31)
    (coeffBound : ∀ k<w,‖transformedCoeff a left k‖≤16*(N:ℝ)*groupScale b)
    (coordBound : ∀ j<rows,‖originalTerm a left j/(z-poles j)‖≤2*groupScale b) :
    ∃ t f,execute (transformedContribution left) t a=some f ∧ Halted (transformedContribution left) f ∧
      t≤18*(a.indices 143000)^2+50*a.indices 143000+
        4*(w*(7*(26*b)+37)+rows*(7*(26*b)+27)+34)+84*rows+
        4*(rows*(7*(26*b)+37)+d*(7*(26*b)+27)+34)+47*d+75 ∧
      (∀ i<d,‖complexWord f.memory (a.indices 132797+2*i)-(complexWord a.memory (a.indices 132797+2*i)+
        4*referenceDot triang (fun j=>originalTerm a left j/(z-poles j)) rows i)‖≤1/(100000*(N:ℝ)^10)) ∧
      (∀ x,x<a.indices 31 → (x<a.indices 132797 ∨ a.indices 132797+2*d≤x) → f.memory x=a.memory x) := by
  obtain ⟨t,g,ex,hh,cost,base,imag,step,raw,stride,width,top,formed,old⟩:=form_thin_coordinates left a pc hSpan vSpan
  have scene:=scene_after_thin left pending small ex base imag step top formed old coeffBound
  obtain ⟨rowsData,num⟩:=original_after_transform left small z poles source vSpan ex base imag step raw stride width top formed old
  have front : a.indices 31≤g.indices 31:=by omega
  have R:=pending_triangular_after_transform ex front old table
  have fr:=thin_transform_frame left ex
  let c:={g with pc:=0}
  have params : GroupPrecision c N b rows w:={scene.parameters with}
  have active : ComplexGroup c N b rows w basis:={scene with parameters:=params}
  have inputs : OriginalNumeratorRows c rows w basis z poles:={rowsData with}
  have tabel : ResidentR c N b d rows triang:={R with}
  have acc : c.indices 132797=a.indices 132797:=fr.1 _ (by decide) (by decide)
  have eq (j : ℕ) (hj : j<rows) : trueComplexProduct c w basis j=originalTerm a left j:=num j hj
  obtain ⟨u,f,go,done,delay,val,keep⟩:=physical_group_contribution c rfl active tabel z poles inputs width
    ((fr.1 132752 (by decide) (by decide)).trans start) ((fr.1 132758 (by decide) (by decide)).trans one)
    ((fr.2 132734 (by decide)).trans scale) nz spacing (by rw [acc];exact sumSpan.trans front)
    (fun j hj=>by rw [eq j hj];exact coordBound j hj)
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ ex hh go,halted_sequence _ _ _ done,by omega,?_,?_⟩
  · intro i hi
    have sum : referenceDot triang (fun j=>trueComplexProduct c w basis j/(z-poles j)) rows i=
        referenceDot triang (fun j=>originalTerm a left j/(z-poles j)) rows i:=by
      unfold referenceDot;apply Finset.sum_congr rfl;intro j hj
      change groupEntry triang i j*(trueComplexProduct c w basis j/(z-poles j))=groupEntry triang i j*(originalTerm a left j/(z-poles j))
      rw [eq j (Finset.mem_range.mp hj)]
    have saved : complexWord c.memory (a.indices 132797+2*i)=complexWord a.memory (a.indices 132797+2*i):=by
      apply Complex.ext <;> apply old <;> omega
    simpa only [relocateState,acc,sum,saved] using val i hi
  · intro x hx hx';exact (keep x (hx.trans_le front) (acc ▸ hx')).trans (old x hx)
end NLARootBatch.Packed
end
