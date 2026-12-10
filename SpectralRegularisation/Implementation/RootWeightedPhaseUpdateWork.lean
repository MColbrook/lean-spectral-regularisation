module

public import SpectralRegularisation.Implementation.RootWeightedPencilFrameWork
public import SpectralRegularisation.Implementation.RootRecurrentWeightedPhaseOutputWork
public import SpectralRegularisation.Implementation.RootRepeatedPenaltyPencilPortsWork
public import SpectralRegularisation.Implementation.RootFirstIndividualUpdatePairWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8000
namespace NLARootRecurrentPhase
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootLiteralFirstSelection
  NLAExternalUniformMatrixBackend NLARootFirstIndividualPencil NLARootIndividualReference NLABalancedRecoveryStageSequence
  NLARootInstalledArrayViews NLAMatrixMemoryRefinement
open scoped Matrix.Norms.L2Operator

abbrev updatePort (k : ℕ) := k∈[110012,110013,110014,110015,118000,120001,120002,120003,120004]

structure UpdateFrame (n : ℕ) (s f : MachineState) : Prop where
  dimension : f.indices 0=n
  grows : s.indices 31≤f.indices 31
  ports : ∀ k, updatePort k → f.indices k=s.indices k
  memory : ∀ j, j<s.indices 31 → f.memory j=s.memory j

theorem update_frame_trans {n : ℕ} {a b c : MachineState} (first : UpdateFrame n a b) (second : UpdateFrame n b c) :
    UpdateFrame n a c :=
  ⟨second.dimension,first.grows.trans second.grows,fun k h=>(second.ports k h).trans (first.ports k h),
    fun j hj=>(second.memory j (hj.trans_le first.grows)).trans (first.memory j hj)⟩

theorem update_frame_penalty {n : ℕ} {s f : MachineState} (nd : s.indices 0=n) (mem : f.memory=s.memory)
    (ix : ∀ i,NLARootRecurrentPenalty.pencilPort i → i≠91010 → f.indices i=s.indices i) : UpdateFrame n s f := by
  refine ⟨(ix _ (by decide) (by decide)).trans nd,(ix 31 (by decide) (by decide)).ge,?_,fun j _=>congrFun mem j⟩
  intro k hk
  simp only [updatePort,List.mem_cons,List.not_mem_nil,or_false] at hk
  apply ix
  · simp only [NLARootRecurrentPenalty.pencilPort,List.mem_cons,List.not_mem_nil,or_false];omega
  · omega

theorem update_frame_pencil {n : ℕ} {s f : MachineState} (pf : PencilFrame n s f) : UpdateFrame n s f := by
  refine ⟨pf.dimension,pf.grows,?_,pf.memory⟩
  intro k hk
  simp only [updatePort,List.mem_cons,List.not_mem_nil,or_false] at hk
  apply pf.kept <;> omega

theorem update_frame_weighted {be : UniformBackend} {n t Fend Ab A j : ℕ} {p q : Polynomial ℂ}
    {r : ℝ} {w z : ℂ} {a b : MachineState}
    (nd : a.indices 0=n) (h : WeightedKernel be n p q r w a b t Fend Ab A j z) :
    UpdateFrame n a (NLARootFirstIndividualPhase.returned b) := by
  refine ⟨(weighted_returned_values nd h).1,(weighted_returned_metadata h 31 (by decide) (by decide)).ge,?_,
    fun i hi=>weighted_returned_memory h i (Or.inl hi)⟩
  intro k hk
  simp only [updatePort,List.mem_cons,List.not_mem_nil,or_false] at hk
  apply weighted_returned_indices h <;> omega

theorem update_pair {q R n : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q) {s f : MachineState}
    (fr : UpdateFrame n s f) (b : s.indices 120001+2*(n*n)≤s.indices 31)
    (e : s.indices 118000+2*(n*n)≤s.indices 31) (u : s.indices 110014+2*n≤s.indices 31)
    (v : s.indices 110015+2*n≤s.indices 31) (scalar : ℂ) (w : (⟨f.registers 127040,f.registers 127041⟩:ℂ)=scalar) :
    ∃ (k : ℕ) (last : MachineState),execute (NLARootFirstIndividualUpdate.pairProgram sch) k {f with pc:=0}=some last ∧
      Halted (NLARootFirstIndividualUpdate.pairProgram sch) last ∧
      k≤29+2*NLAIndividualComplexRankOneUpdateCode.coefficient q R*(n+1)^2 ∧ last.indices 0=n ∧
      f.indices 31≤last.indices 127205 ∧ last.indices 127205+2*(n*n)≤last.indices 111013 ∧
      last.indices 111013+2*(n*n)≤last.indices 31 ∧ (∀ j, j < f.indices 31 → last.memory j=f.memory j) ∧
      readMatrix last.memory (last.indices 127205) n=B n s+scalar • NLARootFirstIndividualPencil.F n s ∧
      readMatrix last.memory (last.indices 111013) n=physicalE n s+scalar • NLARootFirstIndividualPencil.F n s := by
  have Bp:=fr.ports 120001 (by decide)
  have Ep:=fr.ports 118000 (by decide)
  have Up:=fr.ports 110014 (by decide)
  have Vp:=fr.ports 110015 (by decide)
  obtain ⟨k,last,ek,hk,ck,nd,lo,l1,l2,mem,_,_,mb,me⟩:=NLARootFirstIndividualUpdate.pair_call sch hq {f with pc:=0}
    rfl fr.dimension (by change f.indices 120001+_≤_;rw [Bp];exact b.trans fr.grows)
    (by change f.indices 118000+_≤_;rw [Ep];exact e.trans fr.grows)
    (by change f.indices 110014+_≤_;rw [Up];exact u.trans fr.grows)
    (by change f.indices 110015+_≤_;rw [Vp];exact v.trans fr.grows)
  have oldB : B n f=B n s:=NLARootLiteralFirstSelection.matrix_prefix n 120001 s f Bp b fr.memory
  have oldE : readMatrix f.memory (f.indices 118000) n=physicalE n s:=by
    rw [Ep,NLAIndividualAllocatedDirectionsState.matrix_prefix n _ _ _ _ e fr.memory,matrix_words]
    rfl
  have oldF : NLARootFirstIndividualPencil.F n f=NLARootFirstIndividualPencil.F n s:=by
    unfold NLARootFirstIndividualPencil.F
    rw [Up,Vp,NLAIndividualAllocatedDirectionsState.vector_prefix n _ _ _ _ u fr.memory,
      NLAIndividualAllocatedDirectionsState.vector_prefix n _ _ _ _ v fr.memory]
  change readMatrix last.memory (last.indices 127205) n=B n f+(⟨f.registers 127040,f.registers 127041⟩:ℂ) • NLARootFirstIndividualPencil.F n f at mb
  change readMatrix last.memory (last.indices 111013) n=readMatrix f.memory (f.indices 118000) n+
    (⟨f.registers 127040,f.registers 127041⟩:ℂ) • NLARootFirstIndividualPencil.F n f at me
  rw [oldB,oldF,w] at mb
  rw [oldE,oldF,w] at me
  exact ⟨k,last,ek,hk,ck,nd,lo,l1,l2,mem,mb,me⟩
end NLARootRecurrentPhase
end
