module

public import SpectralRegularisation.Implementation.RootWeightedPhaseUpdateWork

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
theorem update_pair_ports {q R n : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q) {s f : MachineState}
    (fr : UpdateFrame n s f) (b : s.indices 120001+2*(n*n)≤s.indices 31)
    (e : s.indices 118000+2*(n*n)≤s.indices 31) (u : s.indices 110014+2*n≤s.indices 31)
    (v : s.indices 110015+2*n≤s.indices 31) (scalar : ℂ) (w : (⟨f.registers 127040,f.registers 127041⟩:ℂ)=scalar) :
    ∃ (k : ℕ) (last : MachineState),execute (NLARootFirstIndividualUpdate.pairProgram sch) k {f with pc:=0}=some last ∧
      Halted (NLARootFirstIndividualUpdate.pairProgram sch) last ∧
      k≤29+2*NLAIndividualComplexRankOneUpdateCode.coefficient q R*(n+1)^2 ∧ last.indices 0=n ∧
      f.indices 31≤last.indices 127205 ∧ last.indices 127205+2*(n*n)≤last.indices 111013 ∧
      last.indices 111013+2*(n*n)≤last.indices 31 ∧ (∀ j, j < f.indices 31 → last.memory j=f.memory j) ∧
      (∀ (i : ℕ), 90000 ≤ i → (i < 111000 ∨ 112000 ≤ i) → (i < 127201 ∨ 127205 < i) → last.indices i=f.indices i) ∧
      (∀ i, 10 ≤ i → last.registers i=f.registers i) ∧
      readMatrix last.memory (last.indices 127205) n=B n s+scalar • NLARootFirstIndividualPencil.F n s ∧
      readMatrix last.memory (last.indices 111013) n=physicalE n s+scalar • NLARootFirstIndividualPencil.F n s := by
  have Bp:=fr.ports 120001 (by decide)
  have Ep:=fr.ports 118000 (by decide)
  have Up:=fr.ports 110014 (by decide)
  have Vp:=fr.ports 110015 (by decide)
  obtain ⟨k,last,ek,hk,ck,nd,lo,l1,l2,mem,ix,reg,mb,me⟩:=NLARootFirstIndividualUpdate.pair_call sch hq {f with pc:=0}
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
  exact ⟨k,last,ek,hk,ck,nd,lo,l1,l2,mem,ix,reg,mb,me⟩
end NLARootRecurrentPhase
end
