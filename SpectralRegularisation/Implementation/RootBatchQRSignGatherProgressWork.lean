module

public import SpectralRegularisation.Implementation.RootBatchQRSignGatherActualRowWork
public import SpectralRegularisation.Implementation.LocalIterationMixedMomentGeometryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLALocalIterationMixedMomentLoopCode NLARootBatch.Gather
def signGatherScan (side : Bool):=code 179011 179001 179014 (signGatherSelectedRow side)
def signRowLocation (a : MachineState) (n i : ℕ):ℕ:=a.indices 179031+2*(i*n)
def signOriginalEntry (a : MachineState) (side : Bool) (n lab k : ℕ):ℂ:=
  NLAPolynomialDegree.readComplex a.memory (a.indices (signOriginalMatrixPort side)) (signGatherCoordinate side n lab k)
structure SignGatherInput (a : MachineState) (side : Bool) (lab : ℕ→ℕ) (n m : ℕ) : Prop where
  dim : a.indices 179000=n
  labels : ∀ i<m,a.memory (signLabelAddr a i)=(lab i:ℝ)
  labelLow : ∀ i<m,signLabelAddr a i<a.indices 179031
  sourceLive : a.indices (signOriginalMatrixPort side)+2*(n*n)+2*n≤a.indices 179031
  bounds : ∀ i<m,lab i<n
structure SignGatherProgress (a s : MachineState) (side : Bool) (lab : ℕ→ℕ) (n count : ℕ) : Prop where
  control : ∀ k,179000≤k → k<179040 → k≠179020 → k≠179021 → k≠179011 → s.indices k=a.indices k
  source : s.indices (signOriginalMatrixPort side)=a.indices (signOriginalMatrixPort side)
  front : s.indices 31=a.indices 31
  outside : ∀ x,x<a.indices 179031 ∨ signRowLocation a n count≤x → s.memory x=a.memory x
  rows : ∀ i<count,∀ k<n,NLAPolynomialDegree.readComplex s.memory (signRowLocation a n i) k=signOriginalEntry a side n (lab i) k

theorem sign_location_step (a : MachineState) (n i : ℕ) : signRowLocation a n (i+1)=signRowLocation a n i+2*n:=by unfold signRowLocation;ring

theorem sign_location_inc {a : MachineState} {n i j : ℕ} (leq : i≤j) : signRowLocation a n i≤signRowLocation a n j:=by
  have p:=Nat.mul_le_mul_right n leq;unfold signRowLocation;omega

theorem sign_source_entry_bound {n label k : ℕ} (side : Bool) (hb : label<n) (hk : k<n) : signGatherCoordinate side n label k<n*n:=by
  have h1:=Nat.mul_le_mul_right n hb;have h2:=Nat.mul_le_mul_right n hk
  change (label+1)*n≤_ at h1;change (k+1)*n≤_ at h2
  rw [Nat.add_mul,Nat.one_mul] at h1 h2
  cases side <;> simp [signGatherCoordinate] <;> omega

theorem sign_gather_next {a s : MachineState} {side : Bool} {lab : ℕ→ℕ} {n m i : ℕ}
    (valid : SignGatherInput a side lab n m) (npos : 0<n) (lt : i<m) (ix : s.indices 179011=i)
    (total : s.indices 179001=m) (one : s.indices 179014=1) (cur : SignGatherProgress a s side lab n i) :
    ∃ t f,execute (signGatherScan side) t {s with pc:=1}=some f ∧
      i*(28*n+64+11*Nat.clog 2 (n+1))+t+2≤(i+1)*(28*n+64+11*Nat.clog 2 (n+1)) ∧
      (signGatherScan side)[f.pc]?=some (.indexAdd 179011 179011 179014 0) ∧ f.indices 179011=i ∧
      f.indices 179001=m ∧ f.indices 179014=1 ∧ SignGatherProgress a (countedLoopBump f 179011 179014 0) side lab n (i+1):=by
  let c:={s with pc:=0}
  have dim : c.indices 179000=n:=(cur.control _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans valid.dim
  have loc : signGatherDest c=signRowLocation a n i:=by
    unfold signGatherDest signRowLocation;rw [dim,show c.indices 179011=i from ix,show c.indices 179031=a.indices 179031 from cur.control _ (by decide) (by decide) (by decide) (by decide) (by decide)]
  have la : signOriginalAddress c=signLabelAddr a i:=by
    unfold signOriginalAddress signLabelAddr;change s.indices 179012+(s.indices 179010+s.indices 179011)*3+1=_
    rw [cur.control _ (by decide) (by decide) (by decide) (by decide) (by decide),cur.control _ (by decide) (by decide) (by decide) (by decide) (by decide),ix]
  have low (x : ℕ) (hx : x<a.indices 179031) : c.memory x=a.memory x:=cur.outside x (Or.inl hx)
  have read : c.memory (signOriginalAddress c)=(lab i:ℝ):=by rw [la,low _ (valid.labelLow _ lt),valid.labels _ lt]
  have op : c.indices (signOriginalMatrixPort side)=a.indices (signOriginalMatrixPort side):=cur.source
  have hb:=valid.bounds i lt
  have safety:=valid.sourceLive
  have lower : a.indices 179031≤signRowLocation a n i:=by unfold signRowLocation;omega
  have room : c.indices (signOriginalMatrixPort side)+2*(if side then lab i else lab i*n)+n*(2*(if side then n else 1))≤signGatherDest c:=by
    rw [op,loc]
    have h:=Nat.mul_le_mul_right n hb;change (lab i+1)*n≤_ at h;rw [Nat.add_mul,Nat.one_mul] at h
    cases h : side <;> simp [h] at safety op ⊢ <;> nlinarith
  obtain ⟨u,g,go,hg,ct,ws,frame,ids,p0,p1,fr⟩:=gather_actual_original_row c rfl side n (lab i) dim npos read room
  obtain ⟨run,stop⟩:=kernel_execute 179011 179001 179014 (signGatherSelectedRow side) {s with pc:=1} g rfl u go hg
  rw [loc] at ws frame
  have old (k : ℕ) (hk : k<n) : NLAPolynomialDegree.readComplex c.memory (c.indices (signOriginalMatrixPort side)) (signGatherCoordinate side n (lab i) k)=signOriginalEntry a side n (lab i) k:=by
    unfold signOriginalEntry;rw [op]
    apply NLALocalIterationMixedMomentGeometry.complex_prefix _ _ _ _ _ low
    have b:=sign_source_entry_bound side hb hk;omega
  have bill : Nat.clog 2 (lab i+1)≤Nat.clog 2 (n+1):=Nat.clog_mono_right _ (by omega)
  refine ⟨_,_,run,?_,stop,(ids _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans ix,
    (ids _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans total,
    (ids _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans one,⟨?_,?_,fr.trans cur.front,?_,?_⟩⟩
  · rw [Nat.add_mul i 1,one_mul];omega
  · intro k hk top v w ne;simpa [countedLoopBump,relocateState,Function.update_of_ne ne] using
      (ids k hk (by omega) (by omega) (by omega) (by omega)).trans (cur.control k hk top v w ne)
  · cases side
    · simpa [countedLoopBump,relocateState,signOriginalMatrixPort] using p1.trans cur.source
    · simpa [countedLoopBump,relocateState,signOriginalMatrixPort] using p0.trans cur.source
  · intro x outside;have more:=sign_location_step a n i
    exact (frame x (by rcases outside with h|h <;> omega)).trans (cur.outside x (by rcases outside with h|h <;> omega))
  · intro j before k hk;rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ before) with eq|prior
    · subst j;exact (ws k hk).trans (old k hk)
    · have priorEnd:=sign_location_inc (a:=a) (n:=n) (show j+1≤ i by omega)
      rw [sign_location_step] at priorEnd
      have keep : NLAPolynomialDegree.readComplex g.memory (signRowLocation a n j) k=NLAPolynomialDegree.readComplex c.memory (signRowLocation a n j) k:=by
        apply NLALocalIterationMixedMomentGeometry.complex_prefix _ _ (signRowLocation a n i) _ _ (fun x hx=>frame x (Or.inl hx));omega
      exact keep.trans (cur.rows j prior k hk)
end NLARootBatch.Packed
end
