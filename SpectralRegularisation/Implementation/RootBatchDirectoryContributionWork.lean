module

public import SpectralRegularisation.Implementation.RootBatchDirectoryTransferWork
public import SpectralRegularisation.Implementation.RootBatchContributionFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANodewiseQuotient

structure SelectedGroup where
  levelBits : ℕ
  size : ℕ
  rank : ℕ
  height : ℕ
  columns : Bool→ℕ→ℕ→ℝ
  triangle : Bool→ℕ→ℕ→ℝ
  target : ℂ
  poles : ℕ→ℂ

/-- Mathematical conditions on the actual words read from the group
directory, persistent matrices, target record, and old accumulator. -/
structure SelectedGroup.Inputs (G : SelectedGroup) (a : MachineState) (N : ℕ) (left : Bool) : Prop where
  pending : PendingThin a N G.levelBits G.size G.rank G.columns
  triangular : ResidentR a N G.levelBits G.height G.size G.triangle
  source : SourceGroupRows a G.size G.rank G.columns G.target G.poles
  small : G.rank≤a.indices 143000
  hSpan : a.indices 132780+2*a.indices 143000*a.indices 143000≤a.indices 31
  vSpan : compactRowBase a left+2*a.indices 143000≤a.indices 31
  scale : a.registers 132734=groupScale G.levelBits
  nz : ∀ i<G.size,G.target≠G.poles i
  spacing : ∀ i<G.size,∀ j<G.size,i≠j → (groupScale G.levelBits)⁻¹≤‖G.poles i-G.poles j‖
  sumSpan : a.indices 132797+2*G.height≤a.indices 31
  coeff : ∀ k<G.rank,‖transformedCoeff a left k‖≤16*(N:ℝ)*groupScale G.levelBits
  coordinate : ∀ j<G.size,‖originalTerm a left j/(G.target-G.poles j)‖≤2*groupScale G.levelBits

def SelectedGroup.clock (G : SelectedGroup) (r : ℕ) :=
  18*r^2+50*r+4*(G.rank*(7*(26*G.levelBits)+37)+G.size*(7*(26*G.levelBits)+27)+34)+84*G.size+
    4*(G.size*(7*(26*G.levelBits)+37)+G.height*(7*(26*G.levelBits)+27)+34)+47*G.height+75

def SelectedGroup.value (G : SelectedGroup) (s : MachineState) (left : Bool) (i : ℕ) : ℂ :=
  4*referenceDot G.triangle (fun j=>originalTerm s left j/(G.target-G.poles j)) G.size i

def fetchContribution (left : Bool) :=sequenceProgram fetchGroup (transformedContribution left)

theorem SelectedGroup.execute_from_directory (G : SelectedGroup) (a : MachineState) (pc : a.pc=0) (left : Bool)
    (N : ℕ) (q : ℕ→ℕ) (natural : ∀ x∈groupNaturalFields,a.memory (a.indices 133005+x.1)=(q x.1:ℝ))
    (data : G.Inputs (directoryView a q) N left) :
    ∃ t f,execute (fetchContribution left) t a=some f ∧ Halted (fetchContribution left) f ∧
      t≤(groupNaturalFields.map (fieldClock q)).sum+35+G.clock (a.indices 143000) ∧
      (∀ i<G.height,‖complexWord f.memory (a.indices 132797+2*i)-
        (complexWord a.memory (a.indices 132797+2*i)+G.value (directoryView a q) left i)‖≤1/(100000*(N:ℝ)^10)) ∧
      (∀ x,x<a.indices 31 → (x<a.indices 132797 ∨ a.indices 132797+2*G.height≤x) → f.memory x=a.memory x) ∧
      (∀ k,133000≤k → f.indices k=a.indices k) ∧ f.indices 132797=a.indices 132797 ∧
      f.indices 132750=a.indices 132750 ∧ ∀ side,f.indices (selectedPanel side)=a.indices (selectedPanel side) := by
  obtain ⟨v,g,load,hl,delay,h⟩:=fetch_visible_group a pc q natural
  let c:={g with pc:=0}
  have s : GroupVisible (directoryView a q) c:=⟨h.memory,h.front,h.indices,h.registers,h.panel⟩
  have zc : c.indices 132752=0:=by rw [s.indices _ (by decide)];simp [directoryView]
  have uc : c.indices 132758=1:=by rw [s.indices _ (by decide)];simp [directoryView]
  have rank : c.indices 143000=a.indices 143000:=by rw [s.indices _ (by decide)];simp [directoryView,groupNaturalFields]
  have acc : c.indices 132797=a.indices 132797:=by rw [s.indices _ (by decide)];simp [directoryView,groupNaturalFields]
  have node : c.indices 132750=a.indices 132750:=by rw [s.indices _ (by decide)];simp [directoryView,groupNaturalFields]
  have front : c.indices 31=a.indices 31:=by rw [s.front];simp [directoryView,groupNaturalFields]
  have mem : c.memory=a.memory:=s.memory
  obtain ⟨t,f,worked,hh,clk,val,old⟩:=selected_group_from_cofactor left (a:=c) rfl
    (s.pending data.pending) (s.triangular data.triangular) G.target G.poles (s.source data.source)
    (by rw [s.indices _ (by decide)];exact data.small)
    (by rw [s.indices 132780 (by decide),s.indices 143000 (by decide),s.front];exact data.hSpan)
    (by rw [s.compact,s.indices 143000 (by decide),s.front];exact data.vSpan)
    zc uc ((s.registers _ (by decide)).trans data.scale) data.nz data.spacing
    (by rw [s.indices _ (by decide),s.front];exact data.sumSpan)
    (fun k hk=>by rw [s.transform];exact data.coeff k hk)
    (fun j hj=>by rw [s.original];exact data.coordinate j hj)
  obtain ⟨high,ac,nod,pan⟩:=contribution_keeps_directory left worked
  have raw (k : ℕ) (hk : 133000≤k) : (directoryView a q).indices k=a.indices k:=by
    have no : ¬∃ o,(o,k)∈groupNaturalFields:=by simp [groupNaturalFields];omega
    simp [directoryView,no,show k≠132752 by omega,show k≠132758 by omega]
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ load hl worked,halted_sequence _ _ _ hh,?_,?_,?_,?_,ac.trans acc,nod.trans node,?_⟩
  · rw [rank] at clk;change v+1+t≤_;unfold SelectedGroup.clock;omega
  · intro i hi;simpa only [relocateState,acc,mem,s.original,SelectedGroup.value] using val i hi
  · intro x hx outside;exact (old x (front ▸ hx) (acc ▸ outside)).trans (congrFun mem x)
  · intro k hk;exact (high k hk).trans ((s.indices k (by omega)).trans (raw k hk))
  · intro side;apply (pan side).trans;apply (s.panel side).trans;cases side <;> simp [directoryView,selectedPanel,groupNaturalFields]
end NLARootBatch.Packed
end
