module

public import SpectralRegularisation.Implementation.RootBatchQRSignScatterCellWork
public import SpectralRegularisation.Implementation.RootBatchSelectedScanStepWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLALocalIterationMixedMomentLoopCode

def signScatterScan:=code 179011 179001 179014 signScatterCell
def signLabelAddr (a : MachineState) (j : ℕ):ℕ:=a.indices 179012+(a.indices 179010+j)*3+1
def signPairAddr (a : MachineState) (lab : ℕ→ℕ) (j : ℕ):ℕ:=a.indices 179013+2*lab j

structure SignScatterInput (a : MachineState) (lab : ℕ→ℕ) (n m : ℕ) : Prop where
  labels : ∀ j<m,a.memory (signLabelAddr a j)=(lab j:ℝ)
  labelLow : ∀ j<m,signLabelAddr a j<a.indices 179013
  bounds : ∀ j<m,lab j<n
  distinct : ∀ i<m,∀ j<m,i≠j → lab i≠lab j
  planar : a.indices 179013+2*n≤a.indices 179009

structure SignScatterProgress (a s : MachineState) (lab : ℕ→ℕ) (m count : ℕ) : Prop where
  indices : ∀ k,5≤k → (k<179020 ∨ 179023<k) → k≠179011 → s.indices k=a.indices k
  reals : ∀ k,4≤k → (k<179020 ∨ 179021<k) → s.registers k=a.registers k
  frame : ∀ x,(∀ j<count,x≠signPairAddr a lab j ∧ x≠signPairAddr a lab j+1) → s.memory x=a.memory x
  realRows : ∀ j<count,s.memory (signPairAddr a lab j)=a.memory (a.indices 179009+j)
  imagRows : ∀ j<count,s.memory (signPairAddr a lab j+1)=a.memory (a.indices 179009+j+m)

theorem sign_scatter_next {a s : MachineState} {lab : ℕ→ℕ} {n m j : ℕ} (valid : SignScatterInput a lab n m)
    (lt : j<m) (ix : s.indices 179011=j) (amount : s.indices 179001=m) (unit : s.indices 179014=1)
    (cur : SignScatterProgress a s lab m j) :
    ∃ t f,execute signScatterScan t {s with pc:=1}=some f ∧
      j*(30+11*Nat.clog 2 (n+1))+t+2≤(j+1)*(30+11*Nat.clog 2 (n+1)) ∧
      signScatterScan[f.pc]?=some (.indexAdd 179011 179011 179014 0) ∧ f.indices 179011=j ∧
      f.indices 179001=m ∧ f.indices 179014=1 ∧ SignScatterProgress a (countedLoopBump f 179011 179014 0) lab m (j+1):=by
  let c:={s with pc:=0}
  have readAddr : signOriginalAddress c=signLabelAddr a j:=by
    unfold signOriginalAddress signLabelAddr;change s.indices 179012+(s.indices 179010+s.indices 179011)*3+1=_
    rw [cur.indices _ (by decide) (by decide) (by decide),cur.indices _ (by decide) (by decide) (by decide),ix]
  have low (x : ℕ) (h : x<a.indices 179013) : c.memory x=a.memory x:=by
    apply cur.frame;intro i ilt;unfold signPairAddr;omega
  have upper (x : ℕ) (h : a.indices 179009≤x) : c.memory x=a.memory x:=by
    apply cur.frame;intro i ilt;have b:=valid.bounds i (by omega);have p:=valid.planar;unfold signPairAddr;omega
  have inword : c.memory (signOriginalAddress c)=(lab j:ℝ):=by rw [readAddr,low _ (valid.labelLow _ lt),valid.labels _ lt]
  obtain ⟨u,g,run,hg,ut,re,im,frame,idx,regs⟩:=sign_scatter_cell c rfl (lab j) inword
  obtain ⟨go,stop⟩:=kernel_execute 179011 179001 179014 signScatterCell {s with pc:=1} g rfl u run hg
  have pair : c.indices 179013+2*lab j=signPairAddr a lab j:=by unfold signPairAddr;rw [show c.indices 179013=a.indices 179013 from cur.indices _ (by decide) (by decide) (by decide)]
  have src : signRealSrc c=a.indices 179009+j:=by
    unfold signRealSrc;change s.indices 179009+s.indices 179011=_;rw [cur.indices _ (by decide) (by decide) (by decide),ix]
  have ims : signImagSrc c=a.indices 179009+j+m:=by unfold signImagSrc;rw [src,show c.indices 179001=m from amount]
  rw [pair] at re im frame
  rw [src,upper _ (by omega)] at re
  rw [ims,upper _ (by omega)] at im
  have distinct (i : ℕ) (il : i<j) : signPairAddr a lab i≠signPairAddr a lab j ∧ signPairAddr a lab i≠signPairAddr a lab j+1 ∧
      signPairAddr a lab i+1≠signPairAddr a lab j ∧ signPairAddr a lab i+1≠signPairAddr a lab j+1:=by
    have ne:=valid.distinct i (by omega) j lt (by omega);unfold signPairAddr;omega
  refine ⟨_,_,go,?_,stop,(idx _ (by decide) (by decide)).trans ix,(idx _ (by decide) (by decide)).trans amount,
    (idx _ (by decide) (by decide)).trans unit,⟨?_,?_,?_,?_,?_⟩⟩
  · have b:=valid.bounds j lt
    have log : Nat.clog 2 (lab j+1)≤Nat.clog 2 (n+1):=Nat.clog_mono_right _ (by omega)
    rw [Nat.add_mul j 1,one_mul];omega
  · intro k hk out ne;simpa [countedLoopBump,relocateState,Function.update_of_ne ne] using (idx k hk out).trans (cur.indices k hk out ne)
  · intro k hk out;exact (regs k hk out).trans (cur.reals k hk out)
  · intro x h;have hj:=h j (by omega);exact (frame x hj.1 hj.2).trans (cur.frame x (fun i hi=>h i (by omega)))
  · intro i hi;rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with eq|before
    · subst i;exact re
    · obtain ⟨v,w,_⟩:=distinct i before;exact (frame _ v w).trans (cur.realRows i before)
  · intro i hi;rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with eq|before
    · subst i;exact im
    · obtain ⟨_,_,v,w⟩:=distinct i before;exact (frame _ v w).trans (cur.imagRows i before)
end NLARootBatch.Packed
end
