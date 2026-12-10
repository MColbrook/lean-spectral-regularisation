module

public import SpectralRegularisation.Implementation.RootIndividualCoordinateNormalizerWork
public import SpectralRegularisation.Implementation.RootIndividualReferenceAlgebraWork
public import SpectralRegularisation.Implementation.IndividualMatrixVectorWork

@[expose] public section

/-! Normalize both physical coordinate tables in disjoint fresh intervals.
The first output and both scale registers survive the second normalization. -/
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualCoordinateCall
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLABalancedRecoveryStageSequence
  NLAVectorProjectionEuclidean NLAPolynomialDegree NLAIndividualMatrixVector NLARootOldPoleOneColumn
  NLARootIndividualReference NLAIndividualCoordinateAdjustment
open scoped BigOperators Matrix.Norms.L2Operator

def pair := sequenceProgram (kernel 110012 128311 128320) (kernel 126020 128312 128321)

theorem read_norm (n a : ℕ) (mem : ℕ→ℝ) : ‖column (readVector n mem a)‖=‖vector n 1 a mem‖ := by
  rw [column_norm]
  congr 1
  apply PiLp.ext
  intro i
  simp [vector,readVector]

theorem value_pos (n a : ℕ) (mem : ℕ→ℝ) (i : Fin n) (nz : readVector n mem a i≠0) :
    0<NLAVectorSquaredSumProgram.value n 1 a mem := by
  rw [value_norm]
  apply sq_pos_of_ne_zero
  apply norm_ne_zero_iff.mpr
  intro zero
  apply nz
  have k:=congrArg (fun v : EuclideanSpace ℂ (Fin n)=>v i) zero
  simpa [vector,readVector] using k

theorem normalized_pair (s : MachineState) (pc : s.pc=0) (n : ℕ) (hn : s.indices 128310=n) (pos : 0<n)
    (src : s.indices 110012+2*n≤s.indices 128311) (src' : s.indices 126020+2*n≤s.indices 128311)
    (sep : s.indices 128311+2*n≤s.indices 128312)
    (nz : ∀ i : Fin n,readVector n s.memory (s.indices 110012) i≠0 ∧ readVector n s.memory (s.indices 126020) i≠0) :
    ∃ t f,execute pair t s=some f ∧ Halted pair f ∧ t≤17+2*NLAVectorNormalizationProgram.clock n ∧
      0<f.registers 128320 ∧ 0<f.registers 128321 ∧
      (∀ i : Fin n,readVector n f.memory (s.indices 128311) i=
        readVector n s.memory (s.indices 110012) i/(f.registers 128320:ℂ)) ∧
      (∀ i : Fin n,readVector n f.memory (s.indices 128312) i=
        readVector n s.memory (s.indices 126020) i/(f.registers 128321:ℂ)) ∧
      (1/2≤‖column (readVector n f.memory (s.indices 128311))‖ ∧ ‖column (readVector n f.memory (s.indices 128311))‖≤1) ∧
      (1/2≤‖column (readVector n f.memory (s.indices 128312))‖ ∧ ‖column (readVector n f.memory (s.indices 128312))‖≤1) ∧
      (∀ i, 90000 ≤ i → f.indices i=s.indices i) ∧
      (∀ i,79 ≤ i → i≠128320 → i≠128321 → f.registers i=s.registers i) ∧
      ∀ i,i < s.indices 128311 ∨ s.indices 128312+2*n ≤ i → f.memory i=s.memory i := by
  subst n
  let n:=s.indices 128310
  let i0 : Fin n:=⟨0,pos⟩
  obtain ⟨u,b,eu,hu,cu,ap,aw,an,bi,br,bm⟩:=normalize 110012 128311 128320 s pc (by decide) (by decide)
    src (value_pos _ _ _ i0 (nz i0).1)
  let c:={b with pc:=0}
  have dim : c.indices 128310=n:=bi _ (by decide)
  have sp : c.indices 126020=s.indices 126020:=bi _ (by decide)
  have dp : c.indices 128312=s.indices 128312:=bi _ (by decide)
  have lowR:=NLAIndividualAllocatedDirectionsState.vector_prefix n (s.indices 126020) (s.indices 128311)
    s.memory b.memory src' (fun i hi=>bm i (Or.inl hi))
  have nzR : 0<NLAVectorSquaredSumProgram.value (c.indices 128310) 1 (c.indices 126020) c.memory := by
    rw [dim,sp]
    apply value_pos _ _ _ i0
    change readVector n b.memory _ i0≠0
    rw [lowR]
    exact (nz i0).2
  obtain ⟨v,d,ev,hv,cv,bp,bw,bn,di,dr,dm⟩:=normalize 126020 128312 128321 c rfl (by decide) (by decide)
    (by rw [sp,dim,dp];omega) nzR
  rw [dim] at cv bw bn dm
  rw [dp] at bw bn dm
  rw [sp] at bw
  change u≤8+NLAVectorNormalizationProgram.clock n at cu
  let f:=relocateState (kernel 110012 128311 128320).length d
  have aeq : f.registers 128320=b.registers 128320:=dr _ (by decide) (by decide)
  have aout:=NLAIndividualAllocatedDirectionsState.vector_prefix n (s.indices 128311) (s.indices 128312)
    b.memory d.memory sep (fun i hi=>dm i (Or.inl hi))
  have qq : ‖column (readVector n f.memory (s.indices 128311))‖=‖vector n 1 (s.indices 128311) b.memory‖:=by
    change ‖column (readVector n d.memory _)‖=_
    rw [aout,read_norm]
  have ss:=read_norm n (s.indices 128312) d.memory
  refine ⟨u+1+v,f,execute_sequence _ _ _ _ _ _ _ eu hu ev,halted_sequence _ _ _ hv,by change u+1+v≤17+2*NLAVectorNormalizationProgram.clock n;omega,
    aeq ▸ ap,bp,?_,?_,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_,?_⟩
  · intro i
    rw [aeq]
    change readVector n d.memory _ i=_
    rw [aout];exact aw i
  · intro i
    change readVector n d.memory _ i=_ / _
    have w:=bw i
    change readVector n d.memory _ i=readVector n b.memory _ i/_ at w
    rw [lowR] at w;exact w
  · rw [qq];linarith only [an.1]
  · rw [qq];exact an.2
  · change 1/2≤‖column (readVector n d.memory _)‖
    rw [ss];linarith only [bn.1]
  · change ‖column (readVector n d.memory _)‖≤1
    rw [ss];exact bn.2
  · intro i hi
    exact (di i hi).trans (bi i hi)
  · intro i hi h1 h2
    exact (dr i hi h2).trans (br i hi h1)
  · intro i hi
    exact (dm i (by rcases hi with ht|ht;exact Or.inl (by omega);exact Or.inr ht)).trans
      (bm i (by rcases hi with ht|ht;exact Or.inl ht;exact Or.inr (by omega)))

end NLARootIndividualCoordinateCall
end
