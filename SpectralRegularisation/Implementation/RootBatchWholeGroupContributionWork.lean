module

public import SpectralRegularisation.Implementation.RootBatchInstalledAccumulationWork
public import SpectralRegularisation.Implementation.RootBatchPublishedGroupCoordinatesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANodewiseQuotient NLARealRegisterFrames

def groupContribution := sequenceProgram publishedGroup installAndAccumulate

theorem published_group_metadata {a f : MachineState} {t : ℕ} (ex : execute publishedGroup t a=some f) :
    (∀ j,132800≤j → f.indices j=a.indices j) ∧ f.indices 132701=a.indices 132701 ∧ f.indices 132702=a.indices 132702 ∧
    f.indices 132797=a.indices 132797 ∧ (∀ j,132700≤j → f.registers j=a.registers j) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply execute_keeps_large_indices _ _ _ _ _ _ ex;unfold programIndexWritesBelow;decide +kernel
  · apply execute_keeps_index _ _ _ _ _ _ ex;unfold programKeepsIndex;decide +kernel
  · apply execute_keeps_index _ _ _ _ _ _ ex;unfold programKeepsIndex;decide +kernel
  · apply execute_keeps_index _ _ _ _ _ _ ex;unfold programKeepsIndex;decide +kernel
  · apply execute_keeps_large_reals _ _ _ _ _ _ ex;unfold programRealWritesBelow;decide +kernel

theorem available_r_after_group {a f : MachineState} {t N b rows w : ℕ} {mat : Bool→ℕ→ℕ→ℝ}
    (table : ResidentR a N b rows w mat) (ex : execute publishedGroup t a=some f)
    (front : a.indices 31≤f.indices 31) (old : ∀ x,x<a.indices 31 → f.memory x=a.memory x) :
    ResidentR f N b rows w mat := by
  obtain ⟨ix,ht,kb,_,regs⟩:=published_group_metadata ex
  have cols (p : Bool) : f.indices (nextColumn p)=a.indices (nextColumn p):=by apply ix;cases p <;> decide
  have bias (p : Bool) : f.indices (nextBias p)=a.indices (nextBias p):=by apply ix;cases p <;> decide
  refine ⟨ht.trans table.count,(ix _ (by decide)).trans table.height,kb.trans table.bits,(regs _ (by decide)).trans table.mesh,
    (regs _ (by decide)).trans table.limit,(regs _ (by decide)).trans table.radix,(regs _ (by decide)).trans table.place,
    table.positive,table.small,table.budget,table.bounds,?_,?_,?_⟩
  · intro p;rw [cols];exact (table.cs p).trans front
  · intro p;rw [bias];exact (table.bs p).trans front
  · intro p;rw [cols,bias];exact (table.data p).transport _ (table.cs p) (table.bs p) old

/-- Form all normalized coordinates of one occupied group, pass exactly their
published contiguous block to the resident triangular matrix, and add its
contribution to the running vector. All operations share one execution. -/
theorem physical_group_contribution {N b rows w r d : ℕ} {basis triang : Bool→ℕ→ℕ→ℝ}
    (a : MachineState) (pc : a.pc=0) (scene : ComplexGroup a N b rows w basis)
    (table : ResidentR a N b d rows triang) (z : ℂ) (poles : ℕ→ℂ)
    (original : OriginalNumeratorRows a rows w basis z poles)
    (rawWidth : a.indices 132755=r) (start : a.indices 132752=0) (one : a.indices 132758=1)
    (scale : a.registers 132734=groupScale b) (nz : ∀ i<rows,z≠poles i)
    (spacing : ∀ i<rows,∀ j<rows,i≠j → (groupScale b)⁻¹≤‖poles i-poles j‖)
    (sumSpan : a.indices 132797+2*d≤a.indices 31)
    (bound : ∀ j<rows,‖trueComplexProduct a w basis j/(z-poles j)‖≤2*groupScale b) :
    ∃ t f,execute groupContribution t a=some f ∧ Halted groupContribution f ∧
      t≤4*(w*(7*(26*b)+37)+rows*(7*(26*b)+27)+34)+84*rows+18*r+
        4*(rows*(7*(26*b)+37)+d*(7*(26*b)+27)+34)+47*d+35 ∧
      (∀ i<d,‖complexWord f.memory (a.indices 132797+2*i)-(complexWord a.memory (a.indices 132797+2*i)+
        4*referenceDot triang (fun j=>trueComplexProduct a w basis j/(z-poles j)) rows i)‖≤1/(100000*(N:ℝ)^10)) ∧
      (∀ x,x<a.indices 31 → (x<a.indices 132797 ∨ a.indices 132797+2*d≤x) → f.memory x=a.memory x) := by
  obtain ⟨t,f,go,hh,cost,ptr,top,words,old⟩:=publish_group_coordinates a pc scene table.positive z poles original rawWidth start one scale nz spacing
  let c:={f with pc:=0}
  have front : a.indices 31≤f.indices 31:=by omega
  have rmeta:=available_r_after_group table go front old
  have cmeta : ResidentR c N b d rows triang:={rmeta with}
  obtain ⟨_,_,_,dest,_⟩:=published_group_metadata go
  have addr : c.indices 132797=a.indices 132797:=dest
  obtain ⟨u,g,ex,hg,delay,vals,kept⟩:=installed_accumulation c rfl cmeta (by change f.indices 132790+2*rows≤f.indices 31;omega)
    (by change f.indices 132797+2*d≤f.indices 31;omega) _ words bound
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hh ex,halted_sequence _ _ _ hg,by omega,?_,?_⟩
  · intro i hi
    have saved : complexWord c.memory (a.indices 132797+2*i)=complexWord a.memory (a.indices 132797+2*i):=by
      apply Complex.ext <;> apply old <;> omega
    simpa only [addr,saved,relocateState] using vals i hi
  · intro x hx hx2;exact (kept x (hx.trans_le front) (addr ▸ hx2)).trans (old x hx)
end NLARootBatch.Packed
end
