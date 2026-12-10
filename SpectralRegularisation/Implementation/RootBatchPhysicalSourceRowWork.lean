module

public import SpectralRegularisation.Implementation.RootBatchColumnwiseQRPanelWork
public import SpectralRegularisation.Implementation.RootBatchOpenSelectedSceneWork
public import SpectralRegularisation.Implementation.RootBatchInitializedRowFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace NLARootBatch.Packed
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANodewiseQuotient
open scoped Matrix.Norms.L2Operator
structure PaperRow (N : ℕ) where
  count : ℕ
  bits : ℕ
  groups : ℕ→SelectedGroup
  fields : ℕ→ℕ→ℕ
  finalFields : ℕ→ℕ
  basis : Bool→ℕ→ℕ→ℝ
  precision : Fin N→ℕ
  coordinates : Fin N→ℂ
  original : Fin N→EuclideanSpace ℂ (Fin N)
  triangle : Matrix (Fin N) (Fin N) ℂ
def PaperRow.ideal {N : ℕ} (s : PaperRow N):=∑ i,s.coordinates i • s.original i
def PaperRow.cost {N : ℕ} (s : PaperRow N) (r : ℕ):=
  groupClockPrefix s.groups s.fields r s.count+(groupNaturalFields.map (fieldClock s.finalFields)).sum+basisProductCost N s.bits+20*N+123

structure PaperRow.Inputs {N : ℕ} (s : PaperRow N) (a : MachineState) (left : Bool) : Prop where
  count : a.indices 133002=s.count
  groups : FrozenTargetGroups (allocatedTarget a) N s.count left s.groups s.fields
  lastRecord : (allocatedTarget a).indices 133001+21*s.count+21≤a.indices 31
  lastWords : ∀ x∈groupNaturalFields,(allocatedTarget a).memory ((allocatedTarget a).indices 133001+21*s.count+x.1)=(s.finalFields x.1:ℝ)
  finalTable : PendingThin (storedScene (groupAt (allocatedTarget a) s.count) s.finalFields) N s.bits N N s.basis
  columnSpan : ∀ p,(storedScene (groupAt (allocatedTarget a) s.count) s.finalFields).indices (columnPort p)+N≤a.indices 31
  biasSpan : ∀ p,(storedScene (groupAt (allocatedTarget a) s.count) s.finalFields).indices (biasPort p)+N≤a.indices 31
  partition : Nonempty (GroupPartition (allocatedTarget a) left N s.count s.groups s.fields s.triangle s.coordinates)
  occupied : ∀ j : Fin s.count,1≤(s.groups j.val).size
  budget : ∀ i,(2*N)^4≤2^(s.precision i)
  coefficient : ∀ i,‖s.coordinates i‖≤2*groupScale (s.precision i)
  columnError : ∀ i,‖mixedQRColumn s.basis s.triangle i-s.original i‖≤1/(groupScale (s.precision i))^8
  idealNorm : ‖s.ideal‖≤2
  gram : ∀ i j,i≤j → ‖((finalBasisMatrix N s.basis)ᴴ*finalBasisMatrix N s.basis-1) i j‖≤1/(groupScale (s.precision j))^2
  output : directionSlot (allocatedTarget a) left+2*N≤a.indices 31

def recoverSourceRow (left : Bool):=sequenceProgram (openSelectedScene left) (initializedQRRow left)
def sourceRowSlot (a : MachineState) (left : Bool):=a.indices (directionPanel left)+2*(a.indices 143010*a.indices 177003)

theorem current_source_slot (a : MachineState) (left : Bool) :
    directionSlot (allocatedTarget (selectedSceneInput a left)) left=sourceRowSlot a left :=by
  cases left <;> simp [directionSlot,sourceRowSlot,directionPanel,allocatedTarget,zeroPrefixState,allocationInput,allocateSumArgs,
    selectedSceneInput,sceneWordResult,sceneArgs,NLANaturalIndexCode.run,NLANaturalIndexCode.applyAssignment,
    NLANaturalIndexCode.destination,NLANaturalIndexCode.value,selectedPanel,sourcePort]

/-- The chosen side selects its own original source width, poles, group
directory and compact cofactors. Output lies at the true selected ordinal. -/
theorem PaperRow.recover {N : ℕ} (s : PaperRow N) (N2 : 2≤N) (a : MachineState) (pc : a.pc=0)
    (left : Bool) (dim : a.indices 177003=N) (h : s.Inputs (selectedSceneInput a left) left) :
    ∃ t f,execute (recoverSourceRow left) t a=some f ∧ Halted (recoverSourceRow left) f ∧
      t≤s.cost (a.indices (sourcePort left 177016)) ∧
      ‖storedSelectedRow f (sourceRowSlot a left) N-s.ideal‖≤1/(10000*(N:ℝ)^4) ∧
      (∀ x,x<a.indices 177027 → (x<a.indices 177011 ∨ a.indices 177011+2≤x) →
        (x<sourceRowSlot a left ∨ sourceRowSlot a left+2*N≤x) → f.memory x=a.memory x) ∧
      f.indices 31=a.indices 177027+12*N :=by
  let c:=selectedSceneInput a left
  obtain ⟨dim0,top,_,_,_,width,_,_,_,old⟩:=selected_scene_ports a left
  obtain ⟨g,pre,hg,eq⟩:=open_selected_scene a pc left
  obtain ⟨part⟩:=h.partition
  obtain ⟨u,f,main,hf,time,err,_,frame,front⟩:=panel_from_columnwise_qr c rfl N s.count s.bits N2 (dim0.trans dim) h.count
    left s.groups s.fields s.finalFields s.basis s.precision s.coordinates s.original s.triangle h.groups h.lastRecord h.lastWords
    h.finalTable h.columnSpan h.biasSpan part h.occupied h.budget h.coefficient h.columnError h.idealNorm h.gram h.output
  have pos:=current_source_slot a left
  change directionSlot (allocatedTarget c) left=sourceRowSlot a left at pos
  rw [pos] at err frame
  change ({g with pc:=0} : MachineState)=c at eq
  rw [←eq] at main
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ pre hg main,halted_sequence _ _ _ hf,?_,err,?_,?_⟩
  · unfold PaperRow.cost;change 21+1+u≤_;change c.indices 143000=_ at width;rw [width] at time;omega
  · intro x hx node slot;exact (frame x (top ▸ hx) slot).trans (old x node)
  · exact front.trans (by rw [show c.indices 31=a.indices 177027 from top])
end NLARootBatch.Packed
end
