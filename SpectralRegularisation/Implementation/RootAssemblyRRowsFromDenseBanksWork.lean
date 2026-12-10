module

public import SpectralRegularisation.Implementation.RootBatchRDirectoryReadyWork
public import SpectralRegularisation.Implementation.RootAssemblyRFreezeAndTransposeWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
namespace NLARootBatch.TriangularPreparation
open DeterministicSpectralRegularisation NLARootBatch.Packed NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups NLAToomStridedGather

def extendR {n : ℕ} (R : CMatrix n) (i j : ℕ) : ℂ :=
  if hi:i<n then if hj:j<n then R ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0

/-- Preconditions on a single state containing the two actual unscaled R banks
and reserved descriptor arenas. All order and location hypotheses are physical. -/
structure BeforeObservedR {n:ℕ} (level:Fin n→ℕ) (R:Bool→CMatrix n) (a:MachineState) : Prop where
  positive : 2≤n
  dim : a.indices 180000=n
  count : a.indices 180012=groupCount level
  metadata : ∀ g, StoredRun level (a.indices 180013) g a.memory
  records : ∀ side, a.indices (descriptorArenaPort side)+21*(groupCount level+1)≤a.indices 31
  separate : ∀ side, a.indices 180013+5*groupCount level≤a.indices (descriptorArenaPort side)
  sourceLive : ∀ side:Bool, a.indices (if side then 178111 else 178241)+2*(n*n)≤a.indices 31
  source : ∀ side:Bool, ∀ i j:Fin n, complexWord a.memory
    (a.indices (if side then 178111 else 178241)) (j.val*n+i.val)=R side i j
  bound : ∀ side,∀ i j,‖R side i j‖≤4
  budget : ∀ g:Fin (groupCount level),(2*n)^4≤2^(2^groupLevel level g)

theorem rows_ready_from_dense_banks {n:ℕ} {level:Fin n→ℕ} {R:Bool→CMatrix n}
    {a:MachineState} (pre:BeforeObservedR level R a) (pc:a.pc=0):
    ∃ t f,execute prepareObservedR t a=some f ∧ Halted prepareObservedR f ∧
      (∀ side,RDirectoryReady level side (extendR (R side)) f) ∧
      f.indices 31=a.indices 31+4*n+4*(n*n) ∧ f.indices 183049=a.indices 31 ∧
      f.indices 180012=groupCount level ∧
      (∀ y,y<a.indices 31 → f.memory y=a.memory y) ∧
      (∀ k,3260≤k → k ∉ [178100,178111,133020,133023,183030,183031,183032,183033,183034,183042,183049] →
        f.indices k=a.indices k) ∧ t≤140*(n+1)^2+4 := by
  obtain ⟨t,f,run,halt,dim,floor,right,left,heap,spans,words,old,keep,time⟩ :=
    prepare_observed_r a pc n pre.dim (pre.sourceLive false) (pre.sourceLive true)
  have ptr:=keep 180013 (by decide) (by decide)
  have arena (side:Bool) : f.indices (descriptorArenaPort side)=a.indices (descriptorArenaPort side) := by
    apply keep <;> cases side <;> decide
  have prior : a.indices 180013+5*groupCount level≤a.indices 31 := by
    have h:=pre.separate false;have h':=pre.records false;omega
  have stored(g:Fin (groupCount level)) : StoredRun level (f.indices 180013) g f.memory := by
    rw [ptr]
    obtain ⟨u,v,w,x,y⟩:=pre.metadata g
    have lim:=g.isLt
    exact ⟨(old _ (by omega)).trans u,(old _ (by omega)).trans v,(old _ (by omega)).trans w,
      (old _ (by omega)).trans x,(old _ (by omega)).trans y⟩
  refine ⟨t,f,run,halt,?_,heap,floor,(keep _ (by decide) (by decide)).trans pre.count,old,keep,time⟩
  intro side
  refine ⟨pre.positive,dim,stored,height_le_dimension level,?_,spans side,pre.budget,?_,?_,?_,?_,?_,?_⟩
  · intro g;rw [←height_run_start_size];exact height_le_dimension level g
  · intro i hi j hj
    simpa [extendR,hi,hj,rowMajorRPort,NLAPolynomialDegree.readComplex,NLAToomStridedGather.complexWord] using (words side i hi j hj).trans (pre.source side ⟨i,hi⟩ ⟨j,hj⟩)
  · intro i hi j hj
    simpa [extendR,hi,hj] using pre.bound side ⟨i,hi⟩ ⟨j,hj⟩
  · rw [floor,heap];omega
  · rw [arena,floor];exact pre.records side
  · rw [ptr,arena];exact pre.separate side
  · rw [floor];cases side
    · change a.indices 31 ≤ f.indices 183030;rw [right];omega
    · change a.indices 31 ≤ f.indices 183031;rw [left];omega
end NLARootBatch.TriangularPreparation
end
