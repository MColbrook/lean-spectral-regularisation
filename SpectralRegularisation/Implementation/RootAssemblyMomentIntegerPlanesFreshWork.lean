module

public import SpectralRegularisation.Implementation.RootBatchMomentIntegerPlanesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
open NLARootBatch.Packed
/-- Strengthens the original integer plane execution with each packed table's allocation floor and both physical dimension words. The body reuses the two-plane packing proof. -/
theorem prepare_fresh_integer_planes (a : MachineState) (pc : a.pc=0)
    (bits rows w : ℕ) (H : ℤ) (M : Bool→ℕ→ℕ→ℤ)
    (height : a.indices 185202=rows) (width : a.indices 185203=w)
    (shift : a.registers 187465=(H:ℝ)) (radix : a.registers 187466=((2^bits:ℕ):ℝ))
    (span : a.indices 185204+2*(rows*w)≤a.indices 31)
    (input : ∀ p i, i<rows → ∀ j,j<w →
      a.memory (a.indices 185204+(if p then rows*w else 0)+(i*w+j))=(M p i j:ℝ)) :
    ∃ t f,execute integerPlanesProgram t a=some f ∧ Halted integerPlanesProgram f ∧
      t≤8*rows+2*(w*(15*rows+12))+89 ∧
      f.indices 31=a.indices 31+2*(rows+w) ∧ f.indices 185204=a.indices 185204 ∧
      (∀ p, f.indices (planeColumn p)+w≤f.indices 31 ∧ f.indices (planeBias p)+rows≤f.indices 31 ∧
        Resident bits rows w H (M p) (f.indices (planeColumn p)) (f.indices (planeBias p)) f.memory) ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧
      (∀ k,186000≤k → f.indices k=a.indices k ∧ f.registers k=a.registers k) ∧
      (∀ p,a.indices 31≤f.indices (planeColumn p) ∧ a.indices 31≤f.indices (planeBias p)) ∧
      f.indices 185202=rows ∧ f.indices 185203=w := by
  obtain ⟨setup,hs,_⟩ := program_correct integerPlanesSetup a pc
  let b := {run integerPlanesSetup a with pc:=0}
  have bi (k : ℕ) (out : k≠185226 ∧ k≠185223 ∧ k≠185224) : b.indices k=a.indices k := by
    simp [b,integerPlanesSetup,run,applyAssignment,destination,value,out.1,out.2.1,out.2.2]
  have bm : b.memory=a.memory := run_memory _ _
  have br : b.registers=a.registers := run_reals _ _
  obtain ⟨u,c,re,hr,uc,rb,rc,rf,rdata,rmem,ri,rr⟩ := prepare_integer_plane b rfl false bits rows w H (M false)
    ((bi _ (by decide)).trans height) ((bi _ (by decide)).trans width)
    ((congrFun br _).trans shift) ((congrFun br _).trans radix)
    (by rw [bi _ (by decide),bi _ (by decide)];omega)
    (by intro i hi j hj;simpa only [bm,bi 185204 (by decide),Bool.false_eq_true,ite_false,Nat.add_zero] using input false i hi j hj)
  let c0 := {c with pc:=0}
  obtain ⟨is,his,_⟩ := program_correct integerImaginarySource c0 rfl
  let d := {run integerImaginarySource c0 with pc:=0}
  have ci (k : ℕ) (hk : 132700≤k) (out : k≠185225 ∧ k≠planeBias false ∧ k≠planeColumn false) :
      c.indices k=b.indices k := ri k hk out.1 out.2.1 out.2.2
  have di (k : ℕ) (out : k≠185204) : d.indices k=c.indices k := by
    simp [d,c0,integerImaginarySource,run,applyAssignment,destination,value,out]
  have dm : d.memory=c.memory := run_memory _ _
  have dr : d.registers=c.registers := run_reals _ _
  have ibase : d.indices 185204=a.indices 185204+rows*w := by
    have c1 := ci 185224 (by decide) (by decide)
    have c2 := ci 185223 (by decide) (by decide)
    simp [d,c0,integerImaginarySource,run,applyAssignment,destination,value,c1,c2,
      b,integerPlanesSetup,height,width]
  have dfront : d.indices 31=a.indices 31+rows+w := by rw [di _ (by decide),rf,bi _ (by decide)]
  have dhi : d.indices 185202=rows := (di _ (by decide)).trans ((ci _ (by decide) (by decide)).trans ((bi _ (by decide)).trans height))
  have dwi : d.indices 185203=w := (di _ (by decide)).trans ((ci _ (by decide) (by decide)).trans ((bi _ (by decide)).trans width))
  have dh : d.registers 187465=(H:ℝ) := (congrFun dr _).trans ((rr _ (by decide)).trans ((congrFun br _).trans shift))
  have dp : d.registers 187466=((2^bits:ℕ):ℝ) := (congrFun dr _).trans ((rr _ (by decide)).trans ((congrFun br _).trans radix))
  obtain ⟨v,e,im,hi,vc,ib,ic,ef,idata,imem,ei,er⟩ := prepare_integer_plane d rfl true bits rows w H (M true)
    dhi dwi dh dp (by rw [ibase,dfront];omega)
    (by intro i hi j hj
        rw [dm,ibase]
        have rEnd : i*w+j<rows*w := by nlinarith [Nat.mul_le_mul_right w hi]
        rw [rmem _ (by rw [bi _ (by decide)];omega),bm]
        exact input true i hi j hj)
  let e0 := {e with pc:=0}
  obtain ⟨restore,hrestore,_⟩ := program_correct integerRestoreSource e0 rfl
  let f := relocateState (program integerPlanesSetup).length
    (relocateState (integerPlaneProgram false).length (relocateState (program integerImaginarySource).length
      (relocateState (integerPlaneProgram true).length (run integerRestoreSource e0))))
  have fm : f.memory=e.memory := run_memory _ _
  have fi (k : ℕ) (out : k≠185204) : f.indices k=e.indices k := by
    simp [f,e0,relocateState,integerRestoreSource,run,applyAssignment,destination,value,out]
  have front : f.indices 31=a.indices 31+2*(rows+w) := by rw [fi _ (by decide),ef,dfront];omega
  have firstPtrs (p : Bool) (hp : p=false) :
      e.indices (planeColumn p)=c.indices (planeColumn p) ∧ e.indices (planeBias p)=c.indices (planeBias p) := by
    subst p
    exact ⟨(ei _ (by decide) (by decide) (by decide) (by decide)).trans (di _ (by decide)),
      (ei _ (by decide) (by decide) (by decide) (by decide)).trans (di _ (by decide))⟩
  refine ⟨3+1+(u+1+(1+1+(v+1+1))),f,
    execute_sequence _ _ _ _ _ _ _ setup hs (execute_sequence _ _ _ _ _ _ _ re hr
      (execute_sequence _ _ _ _ _ _ _ is his (execute_sequence _ _ _ _ _ _ _ im hi restore))),
    halted_sequence _ _ _ (halted_sequence _ _ _ (halted_sequence _ _ _ (halted_sequence _ _ _ hrestore))),
    by omega,front,?_,?_,?_,?_,?_,?_,?_⟩
  · have eb := ei 185224 (by decide) (by decide) (by decide) (by decide)
    have dz := di 185224 (by decide)
    have cz := ci 185224 (by decide) (by decide)
    have ez := ei 185226 (by decide) (by decide) (by decide) (by decide)
    have zz := di 185226 (by decide)
    have zc := ci 185226 (by decide) (by decide)
    simp [f,e0,relocateState,integerRestoreSource,run,applyAssignment,destination,value,
      eb,dz,cz,ez,zz,zc,b,integerPlanesSetup]
  · intro p
    cases p
    · have ptrs := firstPtrs false rfl
      rw [fi (planeColumn false) (by decide),fi (planeBias false) (by decide),ptrs.1,ptrs.2]
      refine ⟨by rw [rc,bi _ (by decide),front];omega,by rw [rb,bi _ (by decide),front];omega,?_,?_⟩
      · intro j hj
        have address : c.indices (planeColumn false)+j<d.indices 31 := by rw [rc,dfront,bi _ (by decide)];omega
        exact (congrFun fm _).trans ((imem _ address).trans ((congrFun dm _).trans (rdata.1 j hj)))
      · intro i hi
        have address : c.indices (planeBias false)+i<d.indices 31 := by rw [rb,dfront,bi _ (by decide)];omega
        exact (congrFun fm _).trans ((imem _ address).trans ((congrFun dm _).trans (rdata.2 i hi)))
    · rw [fi (planeColumn true) (by decide),fi (planeBias true) (by decide)]
      refine ⟨by rw [ic,front,dfront];omega,by rw [ib,front,dfront];omega,?_,?_⟩
      · intro j hj;exact (congrFun fm _).trans (idata.1 j hj)
      · intro i hi;exact (congrFun fm _).trans (idata.2 i hi)
  · intro x hx
    exact (congrFun fm x).trans ((imem x (by rw [dfront];omega)).trans
      ((congrFun dm x).trans ((rmem x (by rwa [bi _ (by decide)])).trans (congrFun bm x))))
  · intro k hk
    have bi' := bi k (by omega)
    have ci' := ci k (by omega) ⟨by omega,by simp [planeBias];omega,by simp [planeColumn];omega⟩
    have di' := di k (by omega)
    have ei' := ei k (by omega) (by omega) (by simp [planeBias];omega) (by simp [planeColumn];omega)
    constructor
    · exact (fi k (by omega)).trans (ei'.trans (di'.trans (ci'.trans bi')))
    · exact (congrFun (run_reals integerRestoreSource e0) k).trans
        ((er k (by omega)).trans ((congrFun dr k).trans ((rr k (by omega)).trans (congrFun br k))))
  · intro p;cases p
    · have ptrs:=firstPtrs false rfl
      rw [fi (planeColumn false) (by decide),fi (planeBias false) (by decide),ptrs.1,ptrs.2,rc,rb,bi 31 (by decide)];exact ⟨by omega,le_rfl⟩
    · rw [fi (planeColumn true) (by decide),fi (planeBias true) (by decide),ic,ib,dfront];omega
  · exact (fi 185202 (by decide)).trans ((ei 185202 (by decide) (by decide) (by decide) (by decide)).trans dhi)
  · exact (fi 185203 (by decide)).trans ((ei 185203 (by decide) (by decide) (by decide) (by decide)).trans dwi)
end NLARootBatch.MomentConstruction
end
